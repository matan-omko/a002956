// rfg host part (included by rfg.cu): prefix DP (lemma R7), jobs, roots, GPU/host tail search, join (R4), exact F.
// Env: RFG_HOST=1 host DFS only; RFG_PREC=1 explicit prefix enumeration instead of the DP (cross-check of R7);
// RFG_DETAIL=1 per-(k,|U|,w) histogram on stderr (host only).
#include <unordered_map>
#include <map>
#include <tuple>
#include <thread>
#include <atomic>
typedef unsigned long long u64;
static void die(const char* msg, int p) { fprintf(stderr, "FATAL: %s (p=%d)\n", msg, p); exit(3); }
static u64 mix64(u64 h) { h ^= h >> 33; h *= 0xff51afd7ed558ccdull; h ^= h >> 33; h *= 0xc4ceb9fe1a85ec53ull; h ^= h >> 33; return h; }
template <int W> struct DS {   // DP state (R7); also the prefix summary key PK (jmin = 0, masks restricted to [u+2, p))
    int jmin, a, eS, nS; Bs<W> bad, aS, aiS;
    bool operator==(const DS& o) const { return memcmp(this, &o, sizeof(DS)) == 0; }
};
template <int W> struct DSH { size_t operator()(const DS<W>& s) const {
    u64 h = mix64((u64)s.jmin * 1000003u + (u64)s.a * 7919u + (u64)s.eS * 131u + (u64)s.nS);
    for (int i = 0; i < W; i++) { h = mix64(h ^ s.bad.w[i]); h = mix64(h ^ s.aS.w[i] * 3); h = mix64(h ^ s.aiS.w[i] * 5); }
    return (size_t)h; } };
template <int W> static DS<W> ds0() { DS<W> s; memset(&s, 0, sizeof(s)); return s; }
template <int W> static void restrictB(Bs<W>& b, int lo) { for (int i = 0; i < W; i++) { int base = i * 64; b.w[i] &= lo <= base ? ~0ull : (lo >= base + 64 ? 0ull : (~0ull << (lo - base))); } }
template <int W> struct JobH { int k, a, u; u64 pc0; std::unordered_map<DS<W>, u64, DSH<W>> pref; };
template <int W> struct TK {
    unsigned int job, ek; Bs<W> key;
    bool operator<(const TK& o) const { if (job != o.job) return job < o.job; if (ek != o.ek) return ek < o.ek; for (int i = 0; i < W; i++) if (key.w[i] != o.key.w[i]) return key.w[i] < o.key.w[i]; return false; }
};
static int P;
static std::vector<int> INV;
static u128 HW[NMAX];
static std::map<std::tuple<int, int, int>, u128> DET;   // (k, |U|, w) -> reps
static bool want_det = false;
static void addh(int k, int nU, int w, u128 v) {
    if (w <= 0 || w >= NMAX) die("weight out of range", P);
    u128 o = HW[w]; HW[w] += v; if (HW[w] < o) die("hist overflow", P);
    if (want_det) DET[std::make_tuple(k, nU, w)] += v;
}
static void addu(u64& x, u64 v) { if (__builtin_add_overflow(x, v, &x)) die("u64 counter overflow", P); }

template <int W> struct RfgState {
    std::vector<JobH<W>> jobs; std::map<std::tuple<int, int, int>, int> jix;
    std::map<TK<W>, u64> tails;
    int job(int u, int k, int a) {
        auto key = std::make_tuple(u, k, a); auto it = jix.find(key); if (it != jix.end()) return it->second;
        JobH<W> J; J.k = k; J.a = a; J.u = u; J.pc0 = 0; jobs.push_back(std::move(J)); jix[key] = (int)jobs.size() - 1; return (int)jobs.size() - 1;
    }
    // a complete prefix of mass u, peak k, peak-set summary s (masks may be unrestricted; safe(S,a) already holds)
    void emit(int u, int k, const DS<W>& s, u64 cnt) {
        if (u == P) { addh(k, s.nS, s.a ? s.eS : 1, cnt); return; }
        if (P - u < u + 2) return;   // R6
        JobH<W>& J = jobs[job(u, k, s.a)];
        if (!s.a) { addu(J.pc0, cnt); return; }
        DS<W> pk = ds0<W>(); pk.a = s.a; pk.eS = s.eS; pk.nS = s.nS; pk.bad = s.bad; pk.aS = s.aS; pk.aiS = s.aiS;
        restrictB(pk.bad, u + 2); restrictB(pk.aS, u + 2); restrictB(pk.aiS, u + 2);
        addu(J.pref[pk], cnt);
    }
    // ---- R7 prefix DP ----
    // The K loops are independent: each thread runs whole K values and records its emits; they are replayed serially in
    // K order, so jobs, prefixes and histogram get exactly the serial emit sequence (RFG_DPTH=1: serial).
    struct Em { int u; DS<W> s; u64 cnt; };
    void dp() {
        const int nth = std::max(1, getenv("RFG_DPTH") ? atoi(getenv("RFG_DPTH")) : 8);
        std::vector<std::vector<Em>> em(P + 1); std::vector<u64> nst(P + 1, 0);
        std::atomic<int> nextK(1);
        auto work = [&]() { for (int K; (K = nextK.fetch_add(1)) <= P;) dpK(K, em[K], nst[K]); };
        std::vector<std::thread> th; for (int i = 1; i < nth; i++) th.emplace_back(work);
        auto ta = std::chrono::steady_clock::now();
        work(); for (auto& t : th) t.join();
        auto tb = std::chrono::steady_clock::now();
        for (int K = 1; K <= P; K++) { for (auto& e : em[K]) emit(e.u, K, e.s, e.cnt); nstates += nst[K]; std::vector<Em>().swap(em[K]); }
        if (getenv("RFG_PT")) fprintf(stderr, "PT dp=%.2fs replay=%.2fs K1=%llu K2=%llu all=%llu\n", std::chrono::duration<double>(tb - ta).count(),
            std::chrono::duration<double>(std::chrono::steady_clock::now() - tb).count(), nst[1], nst[2], nstates);
    }
    void dpK(int K, std::vector<Em>& out, u64& nst) {
        {
            std::vector<std::unordered_map<DS<W>, u64, DSH<W>>> L(P + 1);
            DS<W> s0 = ds0<W>(); s0.jmin = 2; s0.nS = 1; L[K][s0] = 1;
            for (int u = K; u <= P; u++) {
                for (auto& [st, cnt] : L[u]) {
                    if (u == P || P - u >= u + 2) out.push_back(Em{u, st, cnt});   // I4: emit() discards the rest (R6)
                    for (int j = st.jmin; j <= u + 1 && u + j <= P; j++)
                        for (int z = 1; z <= K && u + z * j <= P; z++) {
                            DS<W> ns = st; ns.jmin = j + 1;
                            if (z == K) {
                                if (!st.a) {
                                    if (INV[j] < j) continue;   // safe({1,j}, j) iff 1/j >= j
                                    ns.a = j; ns.nS = 2; ns.bad.zero(); ns.aS.zero(); ns.aiS.zero();
                                    for (int d = 2; d < j; d++) { ns.bad.set(d); ns.bad.set(INV[d]); ns.bad.set(j * d % P); ns.bad.set(j * INV[d] % P); }
                                    ns.aS.set(j); ns.aS.set(j * j % P); ns.aiS.set(INV[j]); ns.aiS.set(1);
                                    ns.eS = 1 + (j * j % P == 1 ? 1 : 0);
                                } else {
                                    if (st.bad.has(j)) continue;
                                    ns.eS += (st.aS.has(j) ? 1 : 0) + (st.aiS.has(j) ? 1 : 0); ns.nS++;
                                    for (int d = 2; d < st.a; d++) { ns.bad.set(j * d % P); ns.bad.set(j * INV[d] % P); }
                                    ns.aS.set(st.a * j % P); ns.aiS.set(j * INV[st.a] % P);
                                }
                            }
                            restrictB(ns.bad, j + 1); restrictB(ns.aS, j + 1); restrictB(ns.aiS, j + 1);
                            const int nu = u + z * j;
                            if (nu == P) { ns.jmin = P + 1; ns.bad.zero(); ns.aS.zero(); ns.aiS.zero(); }   // R7': only (a, eS, |S|) is read
                            else if (P - nu < nu + 2) { Bs<W> lo; lo.zero(); for (int x = 0; x <= P - nu; x++) lo.set(x);   // no job emit ahead:
                                for (int i = 0; i < W; i++) { ns.bad.w[i] &= lo.w[i]; ns.aS.w[i] &= lo.w[i]; ns.aiS.w[i] &= lo.w[i]; } }   // only bits j <= P-nu read
                            addu(L[nu][ns], cnt);
                        }
                }
                nst += L[u].size();
                std::unordered_map<DS<W>, u64, DSH<W>>().swap(L[u]);
            }
        }
    }
    u64 nstates = 0, nprefix = 0;
    // ---- explicit enumeration (cross-check of the R7 DP) ----
    Bs<W> mulset(const Bs<W>& S, int d) { Bs<W> r; r.zero(); for (int x = 1; x < P; x++) if (S.has(x)) r.set(x * d % P); return r; }
    void emitS(int u, int k, const Bs<W>& S) {
        nprefix++;
        DS<W> s = ds0<W>(); s.nS = popB(S);
        Bs<W> S2 = S; S2.clr(1);
        if (!S2.empty()) {
            int a = lowbitB(S2); s.a = a;
            for (int x = 1; x < P; x++) if (S.has(x)) for (int y = 1; y < P; y++) if (S.has(y) && x != y && y * INV[x] % P < a) return;   // !safe
            s.bad.zero(); for (int d = 2; d < a; d++) { Bs<W> m1 = mulset(S, d), m2 = mulset(S, INV[d]); for (int i = 0; i < W; i++) s.bad.w[i] |= m1.w[i] | m2.w[i]; }
            s.aS = mulset(S, a); s.aiS = mulset(S, INV[a]);
            for (int x = 1; x < P; x++) if (S.has(x) && S.has(a * x % P)) s.eS++;
        }
        emit(u, k, s, 1);
    }
    void prec(int K, int u, int jmin, Bs<W> S) {
        emitS(u, K, S);
        for (int j = jmin; j <= u + 1 && u + j <= P; j++)
            for (int z = 1; z <= K && u + z * j <= P; z++) { Bs<W> S2 = S; if (z == K) S2.set(j); prec(K, u + z * j, j + 1, S2); }
    }
};

template <int W> static u64 hleaf_rfg(const Ctx<W>& c, const Nd<W>& s, RfgState<W>& R) {
    int w, ek, nT, Kw; Bs<W> key; unsigned long long pc, p1;
    const int lt = leaf_rfg(c, s, w, pc, p1, key, ek, nT, Kw);
    const RJob<W>& J = c.jobs[s.r];
    if (lt == 1) {
        if (pc) addh(Kw, 1 + nT, w, (u128)pc);
        if (p1) for (int k = Kw + 1; k <= P; k++) { const u64 v = zpc(c, J.u, k); if (v) addh(k, 1, 1, (u128)v); }   // merged root: per-k detail
    }
    else if (lt == 2) { TK<W> t; t.job = s.r; t.ek = ek; t.key = key; addu(R.tails[t], 1); }
    return lt ? 1 : 0;
}
template <int W> static void host_dfs_rfg(const Ctx<W>& c, const Nd<W>& s, RfgState<W>& R, u64& nodes) {
    nodes++; hleaf_rfg(c, s, R);
    Bs<W> cc = cands(c, s);
    for (int wi = 0; wi < W; wi++) { uint64_t w = cc.w[wi]; while (w) { int b = wi * 64 + __builtin_ctzll(w); w &= w - 1; Nd<W> t; if (child(c, s, b, t)) host_dfs_rfg(c, t, R, nodes); } }
}

template <int W> static void run_rfg(int p, size_t ntasks, u64& nodes, double& gpu_s, double& prep_s, std::string& info) {
    auto t0 = std::chrono::steady_clock::now();
    RfgState<W> R;
    if (getenv("RFG_PREC")) { for (int K = 1; K <= p; K++) { Bs<W> S; S.zero(); S.set(1); R.prec(K, K, 2, S); } }
    else R.dp();
    if (getenv("RFG_PT")) fprintf(stderr, "PT after dp %.2fs\n", std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
    // jobs: device table, common bad (R5), R = union of the three masks; order-independent checksum for the R7 diff
    std::vector<RJob<W>> dj(R.jobs.size());
    u64 jsum = 0, npk = 0;
    for (size_t i = 0; i < R.jobs.size(); i++) {
        JobH<W>& J = R.jobs[i]; RJob<W>& D = dj[i];
        memset(&D, 0, sizeof(D)); D.k = J.k; D.a = J.a; D.u = J.u; D.pc0 = J.pc0;
        for (int x = 0; x < p; x++) D.cbad.set(x);
        D.R.zero();
        const u64 jh = mix64(((u64)J.u << 40) ^ ((u64)J.k << 20) ^ (u64)J.a);
        jsum += jh * J.pc0;
        for (auto& [pk, cp] : J.pref) {
            for (int w = 0; w < W; w++) { D.cbad.w[w] &= pk.bad.w[w]; D.R.w[w] |= pk.bad.w[w] | pk.aS.w[w] | pk.aiS.w[w]; }
            jsum += mix64(jh ^ DSH<W>()(pk)) * cp; npk++;
        }
        if (J.a && J.pref.empty()) die("a>=2 job without prefixes", p);
    }
    for (int w = 1; w < NMAX; w++) jsum += mix64(0x5555 + w) * (u64)HW[w];
    if (R.jobs.size() >= 65535) die("too many jobs for Nd.r", p);
    // context
    Ctx<W> c; memset(&c, 0, sizeof(c)); c.m = p; c.d = 1; c.ratio = 1;
    for (int i = 0; i < p; i++) c.mask.set(i);
    std::vector<Bs<W>> qq((size_t)p * p); for (auto& b : qq) b.zero();
    for (int a = 2; a < p; a++) for (int x = 1; x < p; x++) for (int d = 2; d < a; d++) { qq[(size_t)a * p + x].set(x * d % p); qq[(size_t)a * p + x].set(x * INV[d] % p); }
    std::vector<Bs<W>> ilt(p); for (auto& b : ilt) b.zero();   // ilt[a] = {x : 1/x < a} (lemma Q1)
    for (int a = 1; a < p; a++) for (int x = 1; x < p; x++) if (INV[x] < a) ilt[a].set(x);
    std::vector<uint8_t> inv8(p); for (int x = 1; x < p; x++) inv8[x] = (uint8_t)INV[x];
    c.minv = (unsigned int)((((u64)1 << 32) + p - 1) / p);
    for (int x = 0; x < 65536; x++) if (mmod(c, x) != x % p) die("Barrett check", p);
    // R9: merged a = 0 roots, one per mass u (RJob k = 0); zt = per-(u,k) pc0 and suffix sums. RFG_NOMERGE=1: one root per a = 0 job.
    const bool zmerge = !getenv("RFG_NOMERGE");
    std::vector<u64> zt((size_t)(p + 1) * (p + 2) * 2, 0);
    const size_t njobs0 = dj.size();
    if (zmerge) {
        for (size_t i = 0; i < njobs0; i++) if (!dj[i].a) zt[((size_t)dj[i].u * (p + 2) + dj[i].k) * 2] = dj[i].pc0;
        for (int u = 0; u <= p; u++) { u64 sm = 0; bool any = false;
            for (int k = p; k >= 1; k--) { const u64 v = zt[((size_t)u * (p + 2) + k) * 2]; any |= v != 0; addu(sm, v); zt[((size_t)u * (p + 2) + k) * 2 + 1] = sm; }
            if (any) { RJob<W> D; memset(&D, 0, sizeof(D)); D.k = 0; D.a = 0; D.u = u;
                // Z1: pad = zk(u) = max k with pc0(u, k) != 0; check zsuf(u, k) == 0 iff k > zk for k = 1..p+1
                int zk = 0; for (int k = 1; k <= p; k++) if (zt[((size_t)u * (p + 2) + k) * 2]) zk = k;
                for (int k = 1; k <= p + 1; k++) if ((zt[((size_t)u * (p + 2) + k) * 2 + 1] == 0) != (k > zk)) die("Z1 zk check", p);
                D.pad = zk; dj.push_back(D); } }
        if (dj.size() >= 65535) die("too many jobs for Nd.r", p);
    }
    c.jobs = dj.data(); c.qq = qq.data(); c.ilt = ilt.data(); c.inv8 = inv8.data(); c.zt = zt.data();
    prep_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (getenv("RFG_PREPONLY")) { info = " prepdone"; char b[200]; snprintf(b, sizeof b, " dpstates=%llu jobsum=%016llx", R.nstates, jsum); info += b; return; }
    // roots: one per job
    std::vector<Nd<W>> front;
    for (size_t i = 0; i < dj.size(); i++) {
        if (zmerge && i < njobs0 && !dj[i].a) continue;   // covered by the merged root of its mass
        Nd<W> s; memset(&s, 0, sizeof(s)); const int u = dj[i].u;
        s.n.set(0); for (int v = p - u; v < p; v++) s.n.set(v);
        s.sigma = u; s.last = u + 2; s.mlast = 0; s.k = 0; s.r = (uint16_t)i; s.root = 1; s.pad = 0; s.len = 0;
        if (dj[i].k && dj[i].a) s.forb = dj[i].cbad;   // Q1: OK-fail mask of the empty peak set
        front.push_back(s);
    }
    if (getenv("RFG_HOST")) { for (auto& s : front) host_dfs_rfg(c, s, R, nodes); }
    else {
        while (!front.empty() && front.size() < ntasks) {
            std::vector<Nd<W>> nf;
            for (auto& s : front) {
                nodes++; hleaf_rfg(c, s, R);
                Bs<W> cc = cands(c, s);
                for (int wi = 0; wi < W; wi++) { uint64_t w = cc.w[wi]; while (w) { int b = wi * 64 + __builtin_ctzll(w); w &= w - 1; Nd<W> t; if (child(c, s, b, t)) nf.push_back(t); } }
            }
            front.swap(nf);
        }
        std::vector<Frame<W>> items;
        for (auto& s : front) { nodes++; hleaf_rfg(c, s, R); Frame<W> f; f.nd = s; f.c = cands(c, s); if (!f.c.empty()) items.push_back(f); }
        if (!items.empty()) {
            Ctx<W> dc = c;
            RJob<W>* djobs; Bs<W>* dqq; uint8_t* dinv; HSlot<W>* dht; Frame<W>* dbuf[2]; unsigned int *dnext, *dnout; unsigned long long *dh, *dn;
            const int hb = getenv("RFG_HBITS") ? atoi(getenv("RFG_HBITS")) : (p > 181 ? 23 : 20);   // I3: 199 projects to ~4e5 slots
            if (hb < 8 || hb > 26) die("RFG_HBITS out of range [8, 26]", p);
            const unsigned int hcap = 1u << hb;
            { unsigned int z = 0; CK(cudaMemcpyToSymbol(g_hused, &z, 4)); }
            CK(cudaMalloc(&djobs, dj.size() * sizeof(RJob<W>))); CK(cudaMemcpy(djobs, dj.data(), dj.size() * sizeof(RJob<W>), cudaMemcpyHostToDevice));
            CK(cudaMalloc(&dqq, qq.size() * sizeof(Bs<W>))); CK(cudaMemcpy(dqq, qq.data(), qq.size() * sizeof(Bs<W>), cudaMemcpyHostToDevice));
            Bs<W>* dilt; CK(cudaMalloc(&dilt, ilt.size() * sizeof(Bs<W>))); CK(cudaMemcpy(dilt, ilt.data(), ilt.size() * sizeof(Bs<W>), cudaMemcpyHostToDevice));
            CK(cudaMalloc(&dinv, p)); CK(cudaMemcpy(dinv, inv8.data(), p, cudaMemcpyHostToDevice));
            unsigned long long* dzt; CK(cudaMalloc(&dzt, zt.size() * 8)); CK(cudaMemcpy(dzt, zt.data(), zt.size() * 8, cudaMemcpyHostToDevice));
            CK(cudaMalloc(&dht, (size_t)hcap * sizeof(HSlot<W>))); CK(cudaMemset(dht, 0, (size_t)hcap * sizeof(HSlot<W>)));
            dc.jobs = djobs; dc.qq = dqq; dc.ilt = dilt; dc.inv8 = dinv; dc.zt = dzt; dc.ht = dht; dc.hmask = hcap - 1;
            size_t fr = 0, tm = 0; CK(cudaMemGetInfo(&fr, &tm));
            unsigned long long capm = (unsigned long long)(fr * (getenv("RFG_CAPF") ? atof(getenv("RFG_CAPF")) : 0.04)) / sizeof(Frame<W>);
            if (capm > 0xF0000000ull) capm = 0xF0000000ull;
            const unsigned int CAP = std::max<unsigned int>((unsigned int)capm, (unsigned int)items.size() + (1u << 20));
            for (int i = 0; i < 2; i++) CK(cudaMalloc(&dbuf[i], (size_t)CAP * sizeof(Frame<W>)));
            CK(cudaMemcpy(dbuf[0], items.data(), items.size() * sizeof(Frame<W>), cudaMemcpyHostToDevice));
            CK(cudaMalloc(&dnext, 4)); CK(cudaMalloc(&dnout, 4)); CK(cudaMalloc(&dh, NMAX * 8)); CK(cudaMalloc(&dn, 8));
            CK(cudaMemset(dh, 0, NMAX * 8)); CK(cudaMemset(dn, 0, 8));
            int dev; CK(cudaGetDevice(&dev)); cudaDeviceProp pr; CK(cudaGetDeviceProperties(&pr, dev));
            unsigned int nin = items.size(), budget = getenv("ZSG_BUDGET") ? atoi(getenv("ZSG_BUDGET")) : 1024;
            const size_t smb = (size_t)WPB * WCAP * sizeof(Frame<W>) + HC_BYTES(W);   // rewrite: + per-lane tail-key caches
            CK(cudaFuncSetAttribute(kern3<W>, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)smb));
            int occ = 0; CK(cudaOccupancyMaxActiveBlocksPerMultiprocessor(&occ, kern3<W>, WPB * 32, smb)); if (occ < 1) occ = 1;
            const int b3 = pr.multiProcessorCount * occ;
            Frame<W>* dspill; CK(cudaMalloc(&dspill, (size_t)b3 * WPB * SPILL * sizeof(Frame<W>)));
            int cur = 0, rounds = 0;
            auto tg = std::chrono::steady_clock::now();
            while (nin > 0) {
                CK(cudaMemset(dnext, 0, 4)); CK(cudaMemset(dnout, 0, 4));
                const unsigned int tt = (unsigned int)b3 * WPB * 32;
                const unsigned int bud = nin >= 4 * tt ? budget : std::max(32u, (unsigned int)((unsigned long long)budget * nin / (4ull * tt)));
                kern3<W><<<b3, WPB * 32, smb>>>(dc, dbuf[cur], nin, dnext, dbuf[1 - cur], dnout, CAP, bud * 32, dh, dn, dspill);
                CK(cudaGetLastError()); CK(cudaDeviceSynchronize());
                const unsigned int nin0 = nin;
                CK(cudaMemcpy(&nin, dnout, 4, cudaMemcpyDeviceToHost));
                if (getenv("RFG_RT")) { static auto tp = tg; auto tn = std::chrono::steady_clock::now(); unsigned long long gn0; CK(cudaMemcpy(&gn0, dn, 8, cudaMemcpyDeviceToHost));
                    fprintf(stderr, "RT round=%d in=%u out=%u ms=%.1f nodes=%llu\n", rounds, nin0, nin, std::chrono::duration<double>(tn - tp).count() * 1e3, gn0); tp = tn; }
                cur = 1 - cur; rounds++;
                unsigned int gf = 0; CK(cudaMemcpyFromSymbol(&gf, g_fail, 4)); if (gf) die("g_fail (queue full, weight >= NMAX or hash table full)", p);
                unsigned int hu = 0; CK(cudaMemcpyFromSymbol(&hu, g_hused, 4)); if (hu > hcap / 2) die("hash table over half full during the run: raise RFG_HBITS", p);   // I3: early
            }
            gpu_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - tg).count();
            std::vector<unsigned long long> gh(NMAX); unsigned long long gn;
            CK(cudaMemcpy(gh.data(), dh, NMAX * 8, cudaMemcpyDeviceToHost)); CK(cudaMemcpy(&gn, dn, 8, cudaMemcpyDeviceToHost));
            for (int w = 1; w < NMAX; w++) if (gh[w]) { if (gh[w] >> 62) die("device hist near overflow", p); addh(0, 0, w, gh[w]); }
            if (gn >> 62) die("device node count overflow", p);
            nodes += gn;
            std::vector<HSlot<W>> ht(hcap); CK(cudaMemcpy(ht.data(), dht, (size_t)hcap * sizeof(HSlot<W>), cudaMemcpyDeviceToHost));
            size_t used = 0;
            for (auto& s : ht) { if (!s.st) continue; if (s.st != 2) die("hash slot not ready", p); used++;
                TK<W> t; t.job = s.job; t.ek = s.e; for (int i = 0; i < W; i++) t.key.w[i] = s.key[i]; addu(R.tails[t], s.cnt); }
            if (used > hcap / 2) die("hash table over half full: raise RFG_HBITS", p);
            info += " zmerge=" + std::to_string((int)zmerge) + " rounds=" + std::to_string(rounds) + " hslots=" + std::to_string(used);
            cudaFree(djobs); cudaFree(dilt); cudaFree(dzt); cudaFree(dqq); cudaFree(dinv); cudaFree(dht); cudaFree(dbuf[0]); cudaFree(dbuf[1]); cudaFree(dnext); cudaFree(dnout); cudaFree(dh); cudaFree(dn); cudaFree(dspill);
        }
    }
    // join (R4)
    u64 jc = 0;
    for (auto& [tk, ct] : R.tails) {
        JobH<W>& J = R.jobs[tk.job];
        const int e = tk.ek & 0xffff, nT = tk.ek >> 16;
        for (auto& [pk, cp] : J.pref) {
            jc++;
            if (tk.key.meets(pk.bad)) continue;
            int w = pk.eS + e; for (int i = 0; i < W; i++) w += POPC(tk.key.w[i] & pk.aS.w[i]) + POPC(tk.key.w[i] & pk.aiS.w[i]);
            addh(J.k, pk.nS + nT, w, (u128)cp * ct);
        }
    }
    char b[256]; snprintf(b, sizeof b, " jobs=%zu prefkeys=%llu dpstates=%llu prefixes=%llu tailkeys=%zu joincost=%llu jobsum=%016llx",
        R.jobs.size(), npk, R.nstates, R.nprefix, R.tails.size(), jc, jsum);
    info = b + info;
}

int main(int argc, char** argv) {
#define USAGE "usage: rfg P | rfg LO HI   (primes only)\n"
    if (argc < 2 || atoi(argv[1]) <= 0) { fprintf(stderr, USAGE); return 1; }
    const int nhi = (argc > 2 && argv[2][0] != '-') ? 1 : 0;   // "prog M" or "prog LO HI"
    int lo = atoi(argv[1]), hi = nhi ? atoi(argv[2]) : lo; size_t ntasks = getenv("RFG_TASKS") ? atol(getenv("RFG_TASKS")) : 100000;
    want_det = getenv("RFG_DETAIL") != nullptr;
    for (int p = lo; p <= hi; p++) {
        bool prime = p >= 5; for (int i = 2; i * i <= p; i++) if (p % i == 0) prime = false;
        if (!prime) continue;
        if (p > 255) die("p > 255 unsupported (uint8 inverse table)", p);
        P = p; INV.assign(p, 0); for (int x = 1; x < p; x++) for (int y = 1; y < p; y++) if (x * y % p == 1) INV[x] = y;
        memset(HW, 0, sizeof HW); DET.clear();
        auto t0 = std::chrono::steady_clock::now();
        u64 nodes = 0; double gpu_s = 0, prep_s = 0; std::string info;
        const int W = std::max((p + 63) / 64, getenv("ZSG_WMIN") ? atoi(getenv("ZSG_WMIN")) : 1);
        if (TOP32 && W == 4 && p > 224) die("TOP32 build: W = 4 needs m <= 224 (lemma T1)", p);
        if (p > 64 * W) die("mask width", p);
        if (W == 1) run_rfg<1>(p, ntasks, nodes, gpu_s, prep_s, info);
        else if (W == 2) run_rfg<2>(p, ntasks, nodes, gpu_s, prep_s, info);
        else if (W == 3) run_rfg<3>(p, ntasks, nodes, gpu_s, prep_s, info);
        else if (W == 4) run_rfg<4>(p, ntasks, nodes, gpu_s, prep_s, info);
        else die("W > 4", p);
        if (getenv("RFG_PREPONLY")) { printf("%d prep %.2fs%s\n", p, prep_s, info.c_str()); continue; }
        // F = sum_w hist[w] (p-1)/w (R1); every bin must be integral
        u128 F = 0, canon = 0;
        for (int w = 1; w < NMAX; w++) if (HW[w]) {
            canon += HW[w];
            u128 z = HW[w] * (u128)(p - 1); if (z / (p - 1) != HW[w]) die("F overflow", p);
            if (z % w) { fprintf(stderr, "FATAL: non-integral bin w=%d (p=%d)\n", w, p); exit(4); }
            F += z / w;
        }
        if (want_det) for (auto& [k3, v] : DET) fprintf(stderr, "D p=%d k=%d nU=%d w=%d reps=%s\n", p, std::get<0>(k3), std::get<1>(k3), std::get<2>(k3), u128s(v).c_str());
        double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("m=%d F=%s canon=%s nodes=%llu t=%.2fs rule=peak-ratio gpu=%.2fs prep=%.2fs W=%d%s\n", p, u128s(F).c_str(), u128s(canon).c_str(), nodes, secs, gpu_s, prep_s, W, info.c_str());
        fflush(stdout);
    }
}
