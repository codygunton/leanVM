module

public import ProverAsm.Layout.X64.Build.RunD
public import ProverAsm.Layout.X64.Build.D1Drain
public import ProverX64V3Clmul.Runtime.Join

/-!
# `g_powers`' dispatch (D1): the hand-off at `split_stack`'s start

Both ways D1 reaches `c339`, the runtime is the one a dispatch leaves (`RunD` with no block given back, `RunW.toD`),
with `g_powers`' buffer's words: the facts S2 starts from (`P339`), which state no pool.

- `c339_inline`: the inline path keeps the start's bytes (`RunB`), so with two threads or more the pool is the start's;
- `c339_join`: after `drain`'s join (`c339Q`, `PJ`) the pool is between two dispatches again: its words are the cut's
  (`wPool`: both locks free, no payload, the workers' array and its length), the statics and the `Pool`'s mapped bytes
  kept (`pool_c339`). There the `Pool`'s region goes.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **No panic along the dispatch**: `GLOBAL_PANIC_COUNT` kept since the start (`KeptBytes`, none of the pool's
memory). -/
theorem RunW.noPanic (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState} {d : MachineData}
    (hr : RunW rt σs T pool wp cell sc m0 σ d) : NoPanic d.dmem := by
  obtain ⟨-, -, -, -, -, -, -, -, hnp⟩ := h.2.2.2.2.1.1
  exact hr.word hnp (fun i hi => .inl (.inl (.inr (.inr (.inr (.inr (inR _ hi)))))))
    (fun i hi hp => h.frame.sharedApart.1 _ hp.mem (.inr (.inr (.inr (inR _ hi)))))

/-- **`RunW` is `RunD`** where with two threads or more the pool is between two dispatches, no block given back: the
scratches' lines those of the start, the pool ready again, the read-only data kept, `TABLES` and its buffers the start's
(`KeptBytes`). -/
theorem RunW.toD (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState} {d : MachineData}
    (hr : RunW rt σs T pool wp cell sc m0 σ d) (hk : Kept m0.dmem d.dmem) (hpool : 2 ≤ T → PoolAt pool wp T d.dmem) :
    RunD rt σs T pool wp cell sc m0 [] σ d := by
  have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → d.dmem.get? q = m0.dmem.get? q := fun hT q hq =>
    array_kept h hT hr hq
  have hpm := ProverX64V3Clmul.Runtime.poolMem_congr_of (p := pool) harr
  have hmap : ∀ {q}, PoolMem pool wp T m0.dmem q → (m0.dmem.get? q).isSome := fun hq =>
    (h.2.2.2.2.1.1.2.1 hq.1).pool.2.2.2.2.2.2.2.2.2.2.2.1 _ hq
  have hpown : ∀ q, PoolMem pool wp T m0.dmem q → ¬ σ.own q := fun q hq ho => by
    rcases hr.1.2.2.2.1 q ho with hs | hu
    · exact (h.2.2.2.2.1.1.2.1 hq.1).own q hq hs
    · have := hmap hq
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
  have hready : PoolReady σ T pool wp cell sc d.dmem := by
    obtain ⟨-, -, -, -, hcell, hcnw, hpl, hpm12, -⟩ := h.2.2.2.2.1.1
    exact ⟨⟨hr.topology h, fun hT => (h.2.2.2.2.1.1.2.1 hT).of_pool (hpool hT) (harr hT) hpown, hr.workerId h,
      hr.tls h hk, hcell, hcnw,
      fun hT => (hpl hT).of_agree hT (harr hT) fun b hb _ => hr.2.1.1 b hb, fun i hi => hk _ (hpm12 i hi),
      hr.noPanic h⟩, h.2.2.2.2.1.2⟩
  have hgp := h.gpow
  have hla0 := h.rtPre.2.2.1
  -- `TABLES` and its buffers, kept since the start
  have hT : ∀ p, ProverAsm.Contract.Layout.T56 p ∨ InRegions (gPowBlocks m0.dmem) p →
      d.dmem.get? p = m0.dmem.get? p := fun p hp => by
    have hm : (m0.dmem.get? p).isSome := by
      rcases hp with hp | ⟨b, hb, hin⟩
      · obtain ⟨j, hj, rfl⟩ := inRange_eq hp
        exact hgp.2.1 j hj
      · obtain ⟨j, hj, rfl⟩ := inRange_eq hin
        exact (hla0.2.2 b (gPowBlocks_live hgp.2 b hb)).1 j hj
    refine hr.2.2 p (.inr (.inr (.inr hp))) (fun hw => ?_) hm
    rcases hp with hp | ⟨b, hb, hin⟩
    · exact (h.frame.sharedApart.2.2.2 p (.inl hw.mem)).2.2.2 ⟨_, List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)), hp⟩
    · exact h.gbPool b hb p hin hw.mem
  have hgb : gPowBlocks d.dmem = gPowBlocks m0.dmem := gPowBlocks_agree fun p hp => hT p (.inl hp)
  refine ⟨⟨sc.lines, ⟨hr.1.1, hr.1.2.1, hr.1.2.2.1⟩, fun b hb _ _ => hr.2.1.1 b hb, hready,
    fun q hq => (hpm q).mp hq, fun i hi p hp => .inl (.inr (.inr ⟨i, hi, hp⟩)),
    fun b hb hn p hp => .inl (hr.2.1.2 b hb hn p hp), fun p ho => ?_⟩, fun q hq hm => ?_,
    hgp.transfer (fun i hi ho => ?_) (fun b hb => hr.2.1.1 b (gPowBlocks_live hgp.2 b hb)) hT,
    fun b hb => .inl (hgb ▸ hb)⟩
  · rcases hr.1.2.2.2.1 p ho with hs | hu
    · exact .inl hs
    · exact .inr (.inl hu)
  · obtain ⟨r, hr', hin⟩ := hq
    obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    obtain ⟨-, hro⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r (rodD_ro hr')
    have hK : KeptBytes pool wp T cell sc m0.dmem (r.1 + BitVec.ofNat 64 j) := by
      simp only [rodD, List.mem_append] at hr'
      rcases hr' with (hv | ht) | hb
      · exact .inr (.inr (.inl ⟨r, List.mem_append_left _ hv, hin⟩))
      · simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_singleton] at ht
        subst ht
        exact .inr (.inl hin)
      · exact .inr (.inr (.inl ⟨r, List.mem_append_right _ hb, hin⟩))
    exact hr.2.2 _ hK (fun hp => (hro j hj).2 hp.mem) hm
  · rcases hr.1.2.2.2.1 _ ho with hs | hu
    · exact hgp.1 i hi hs
    · have := hgp.2.1 i hi
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this

section
variable {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut's zero word** holds `0` at the cut. -/
theorem cut_zero (hA : At2 k m0 fsz Out H A P g st) {r o n : Nat} (hw : ⟨r, o, n, .lit 0⟩ ∈ A.words) :
    WordAt st.data.dmem ((A.envAt k g st.data).base r + BitVec.ofNat 64 o) n 0 :=
  ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun i hi => by
    rw [add_ofNat_add]
    refine (hA.m.known _ hw i hi).trans ?_
    rw [ProverAsm.Commit.X64.Keep.byteOf_digit]
    simp [Sym.eval]

end

/-- **The facts at `split_stack`'s start** (`c339`), for any number of threads: `PR` with the runtime a dispatch leaves
(`RunD`, no block given back) and `g_powers`' buffer's words (`GBuf`), no pool stated. -/
abbrev P339 (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (k : Nat)
    (tb : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR (fun σ d' => RunD rt σs T pool wp cell sc m0 [] σ d' ∧ GBuf g d') σs T 0 wp k tb (tb + addrOf inTaskDtpoffLabel) m0
    g d

/-- **The pool between two dispatches at `c339Q`**: the cut's `Pool` words, the statics and the mapped bytes kept. -/
theorem pool_c339 [Fact (2 ≤ T)] (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 8 Out H c339Q P g st) {σ : RtState}
    (hr : RunW rt σs T pool wp cell sc m0 σ st.data) (h83 : g 83 = pool) (h86 : g 86 = wp)
    (hT : (g 84).toNat + (g 85).toNat = T) : PoolAt pool wp T st.data.dmem := by
  have hpp := h.2.2.2.2.1.1.2.1 (twoLe T)
  have hk : Kept m0.dmem st.data.dmem := hA.kept
  obtain ⟨p1, p2, p3, p4, -, -, -, -, p9, p10, p11, p12, -⟩ := hpp.pool
  have harr : ∀ q, InRange wp (workerBytes * T) q → st.data.dmem.get? q = m0.dmem.get? q := fun q hq =>
    array_kept h (twoLe T) hr hq
  have hpm := ProverX64V3Clmul.Runtime.poolMem_congr (p := pool) harr
  have hbP : (c339Q.envAt k g st.data).base rPool = pool := h83
  -- the statics, kept
  have st8 : ∀ i < 12, KeptBytes pool wp T cell sc m0.dmem (addrOf poolLabel + BitVec.ofNat 64 i) ∧
      ¬ PoolW pool wp T m0.dmem (addrOf poolLabel + BitVec.ofNat 64 i) := fun i hi =>
    have hin := inR (addrOf poolLabel) (show i < poolStaticBytes by unfold poolStaticBytes; omega)
    ⟨.inl (.inl (.inr (.inr (.inl hin)))), fun hp => h.frame.sharedApart.1 _ hp.mem (.inr (.inl hin))⟩
  have w1 : WordAt st.data.dmem (addrOf poolLabel) 8 pool.toNat :=
    hr.word p1 (fun i hi => (st8 i (by omega)).1) fun i hi => (st8 i (by omega)).2
  have e8 : ∀ i, addrOf poolLabel + 8#64 + BitVec.ofNat 64 i = addrOf poolLabel + BitVec.ofNat 64 (8 + i) :=
    fun i => add_ofNat_add _ 8 i
  have w2 : WordAt st.data.dmem (addrOf poolLabel + 8#64) 4 0 :=
    hr.word p2 (fun i hi => by rw [e8 i]; exact (st8 _ (by omega)).1) fun i hi => by
      rw [e8 i]
      exact (st8 _ (by omega)).2
  -- the cut's words
  have z : ∀ {o n : Nat}, ⟨rPool, o, n, .lit 0⟩ ∈ c339Q.words →
      WordAt st.data.dmem (pool + BitVec.ofNat 64 o) n 0 := fun hw => hbP ▸ cut_zero hA hw
  have lock : ∀ {o : Nat}, ⟨rPool, o, 4, .lit 0⟩ ∈ c339Q.words → ⟨rPool, o + 4, 1, .lit 0⟩ ∈ c339Q.words →
      WordAt st.data.dmem (pool + BitVec.ofNat 64 o) 5 0 := fun h4 h1 =>
    ProverX64V3Clmul.Runtime.WordAt.zero_append (z h4) (by rw [ProverX64V3Clmul.Runtime.add_off]; exact z h1)
  have hwk : WordAt st.data.dmem (pool + BitVec.ofNat 64 poolWorkers) 8 wp.toNat := by
    have := cut_word8 hA (r := rPool) (o := 576) (v := .var 86) (by simp [c339Q, wPool])
    rw [hbP] at this
    exact h86 ▸ this
  have hTl : T < 2 ^ 64 := p9.2 ▸ wordOf_lt _ _ 8
  have hwl : WordAt st.data.dmem (pool + BitVec.ofNat 64 poolWorkersLen) 8 T := by
    have := cut_word8 hA (r := rPool) (o := 584) (v := nThreads) (by simp [c339Q, wPool])
    rw [hbP] at this
    have e : (nThreads.eval (c339Q.envAt k g st.data)).toNat = T := by
      show (BinOp.apply .add .W64 (g 84) (g 85)).toNat = T
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hT
    exact e ▸ this
  exact ⟨w1, w2, fun i hi => hk _ (p3 i hi), p4,
    lock (by simp [c339Q, wPool, poolDispatchLock]) (by simp [c339Q, wPool, poolDispatchLock]),
    lock (by simp [c339Q, wPool, poolPanicLock]) (by simp [c339Q, wPool, poolPanicLock]),
    z (by simp [c339Q, wPool, poolPanicPayload]), hwk, hwl,
    fun i hi => hk _ (p10 i hi), p11, fun q hq => hk _ (p12 q ((hpm q).mp hq)), hr.noPanic h⟩

/-- **The inline path's hand-off**: `cD`'s facts and the buffer's words give `P339`. -/
theorem c339_inline (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H c339
      (fun g d => PD rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 g d ∧ GBuf g d) g st) :
    At2 k m0 8 Out H c339 (P339 rt σs T pool wp cell sc k tb m0) g st := by
  obtain ⟨⟨⟨⟨hB, σ, hr, hb⟩, h23⟩, h83, h86, hT, h87⟩, hG⟩ := hA.p
  have hready := poolReady_at h hA.kept hr.2.2 hr.2.1.1 hr.1.2.2.2.1
  exact { hA with
    p := ⟨⟨⟨hB, σ, ⟨hr.toW.toD h hA.kept fun hT => (hready.1.2.1 hT).pool, hG⟩, hb⟩, h23⟩, h83, h86, hT, h87⟩ }

/-- **The pool path's hand-off**: `c339Q`'s state, with the dispatch's facts after `drain` (`PJ`), is at `c339` with
`P339`. The `Pool`'s region goes; its bytes are outer memory. -/
theorem c339_join [Fact (2 ≤ T)] (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c339Q
      (PJ rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    ∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c339
      (P339 rt σs T pool wp cell sc k tb m0) g st := by
  obtain ⟨⟨⟨⟨hB, σ, hr, hb⟩, h23⟩, h83, h86, hT, h87⟩, hG⟩ := hA.p
  have hD := hr.toD h hA.kept fun _ => pool_c339 h hA hr h83 h86 hT
  obtain ⟨hok, hcov⟩ := c339Q_ok
  set g' := gOf σQ0 (c339Q.envAt k g st.data) with hg'
  have he : ∀ j, j ≠ 83 → g' j = g j := fun j hj => by
    have e : σQ0.lookup j = none := by simp only [σQ0, List.lookup, show (j == 83) = false from beq_false_of_ne hj]
    simp only [hg', gOf, sv, e, Option.getD_none]
    rfl
  have h83' : g' 83 = 0 := rfl
  have h87' : g' 87 = addrOf ".LCPI325_0" := (he 87 (by decide)).trans h87
  have hP : P339 rt σs T pool wp cell sc k tb m0 g' st.data :=
    PR.rebase (R := fun σ' d' => σ' = σ ∧ d' = st.data) ⟨⟨⟨hB, σ, ⟨rfl, rfl⟩, hb⟩, h23⟩, h83, h86, hT, h87⟩
      (fun j _ hj => he j hj) h83' (by
        rintro _ ⟨rfl, -⟩
        refine ⟨hD, ?_⟩
        rw [GBuf, he 22 (by decide), he 26 (by decide)]
        exact hG)
  have hfresh : Fresh2 m0 st.data (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) c339 g' rPool := by
    refine fresh_swap hA (B := c339) (n := 640) (n' := 0) rfl rfl rfl (by decide) (by decide) (by decide) he
      (fun i hi => absurd hi (Nat.not_lt_zero i)) ?_ (fun _ b2 n2 _ _ _ => ?_)
      (fun i hi => absurd hi (Nat.not_lt_zero i)) <;> rw [h83']
    · unfold NoWrap
      decide
    · exact apart_nil b2 n2
  refine ⟨g', At2.next_out (B := c339) (σ := σQ0) (p := rPool) (lim := []) (H' := fun _ _ => False)
    (P' := P339 rt σs T pool wp cell sc k tb m0) hA hA.m hA.pc hok hfresh
    (fun q hq => aliasD_of hA (n := 640) (n' := 0) (rest := []) rfl rfl (B := c339) (rest' := []) rfl
      (he 23 (by decide)) (he 56 (by decide)) h87' _ q hq)
    (boundsD_at h hA (B := c339) rfl rfl rfl (he 17 (by decide)) h87' _)
    (fun q hq => ?_) hP⟩
  replace hq : InLim (c339Q.envAt k g st.data) dirtyQ q := by
    rw [List.append_nil] at hq
    exact hq.resolve_right id
  rcases inLim_append.mp hq with hq | hq
  · exact .inl (covered_all (fun _ _ => rfl) hcov hq)
  -- a byte of the `Pool`: outer memory
  obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := hq
  obtain rfl := List.mem_singleton.mp hq'
  rw [show (c339Q.envAt k g st.data).regions[rPool]? = some (g 83, 640) from rfl, h83] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  have hpm : PoolMem pool wp T m0.dmem q :=
    ⟨twoLe T, .inl ((inRange_iff (h.2.2.2.2.1.1.2.1 (twoLe T)).pool.2.2.2.1).mpr ⟨by simpa using h1, h2⟩)⟩
  exact .inr (.inr ⟨.inr (.inr (.inr (.inl hpm))), pool_off h hpm⟩)

end

end

end ProverAsm.Layout.X64.Build
