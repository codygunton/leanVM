module

public import ProverAsm.Layout.X64.Build.D1Inline
public import ProverAsm.Layout.X64.Build.Past
public import ProverAsm.Layout.X64.Build.D1Site
public import ProverAsm.Layout.X64.Build.Cuts
public import ProverX64V3Clmul.Mle.FillTab.PoolLock
public import ProverX64V3Clmul.Trace.Append.Body.XRelease
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.FillTab.Exec
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import ProverAsm.Layout.X64.Build.Cuts

/-!
# `g_powers`' dispatch (D1): the publication, from 230 to the store that opens the dispatch (259) (x86-64)

`POOL` is set up, so R13 is the pool; the dispatch lock is taken (`536(%r13)`, its address at `120(%rsp)`); no thread
panics (`80(%rsp)`
is `0`) and the lock is not poisoned; the job's three words are stored and the two counters cleared. `pub_run`: the
walk, from the values that
the pool has between two dispatches. The other exits (`POOL` not set up, a contended lock, a panicking thread, a
poisoned lock) are the walk's
other leaves, and their tests fail. `pub_open`: the state is `AtOpen`.
-/

namespace ProverAsm.Layout.X64.Build.D1

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Mle.FillTab (isAt retOk_of_isAt wordAt_of_bytesAt_n region_byte)
open ProverX64V3Clmul.Trace (eval_load writesIn get?_of_unwritten)

set_option Elab.async false

@[expose] public section

/-- At the publication's start: region 0 the frame's `2888` bytes, region 1 the `Pool` (`POOL`'s word), region 2
`POOL`, region 3
`GLOBAL_PANIC_COUNT`. -/
def pubS : SState := initRo [2, 3] [2888, 640, 12, 8] [(.rsp, .ptr 0 0)] [(poolLabel, 2), (globalPanicCountLabel, 3)]
    [] [(.load 2 0 8, 1, 0)]

/-- The end (259), and the blocks of the other exits. -/
abbrev pubCuts : List Nat := [259, 1309, 1313, 1321, 1329]

/-- The panic count, doubled. -/
abbrev dblU : Sym := .bin .shl .W64 (.load 3 0 8) (.lit 1)

/-- The other exits' tests: `POOL` not set up, a panicking thread, the lock poisoned, the lock contended. -/
abbrev pubBad : List (SBool × Bool) :=
  [(.not (.cmp .eq .W32 (.bin .and .W32 (.load 2 8 4) (.load 2 8 4)) (.lit 0)), true),
    (.not (.cmp .eq .W64 (.bin .and .W64 dblU dblU) (.lit 0)), true),
    (.not (.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 1 540 1)) (.un (.zext .W8) .W32 (.load 1 540 1)))
        (.lit 0)), true),
    (.cmp .eq .W32 (.lit 0) (.load 1 536 4), false)]

/-- The publication's writes. -/
def pubW : List Write :=
  [⟨1, 384, 8, .lit 0⟩, ⟨1, 128, 8, .lit 0⟩, ⟨1, 528, 8, .reg .rbx⟩, ⟨1, 520, 8, .label gPowersVtableLabel⟩, ⟨1, 512,
      8, .ptr 0 320⟩,
    ⟨0, 80, 4, .lit 0⟩, ⟨1, 536, 4, .lit 1⟩, ⟨0, 120, 8, .bin .add .W64 (.load 2 0 8) (.lit 536)⟩]

end

sym_walk wPubl := run code jt pubCuts 230 pubS

sym_walk wPubl3 := run code jt pubCuts 233 pubS

public section

/-- What a leaf is: 259 with the publication's writes, or an exit whose test is one of `pubBad`. -/
abbrev PubLeaf (lf : Leaf) : Prop :=
  isAt lf.stop = true ∧ ((lf.stop = .at 259 ∧ lf.S.reg .rsp = some (.ptr 0 0) ∧ lf.S.reg .r13 = some (.load 2 0 8) ∧
    lf.S.reg .r15 = some (.reg .r15) ∧ lf.S.mem = pubW ∧ writesIn [0, 1] lf.S = true) ∨ ∃ c ∈ pubBad, c ∈ lf.conds)

/-- **The leaves**, from the test of `POOL` (230) and from the instruction after it (233). -/
theorem pubLeaves {s : Nat} (hs : s = 230 ∨ s = 233) : ∃ lv, run code jt pubCuts s pubS = some lv ∧ ∀ lf ∈ lv,
    PubLeaf lf := by
  rcases hs with rfl | rfl
  · exact ⟨_, wPubl, by decide +kernel⟩
  · exact ⟨_, wPubl3, by decide +kernel⟩

/-- **What the publication leaves** at 259, from the memory `d0` at 230: the pool at `pool`, the frame at `F`, the
task count `t`. -/
structure PubEnd [Host] (k : Nat) (pool F base t : BitVec 64) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 259)
  rsp : rspOf st.data = F
  r13 : reg st.data .r13 = pool
  r15 : reg st.data .r15 = base
  df : st.data.df = false
  kept : Kept d0 st.data.dmem
  off : ∀ q, ¬ InRange pool 640 q → ¬ InRange (F + BitVec.ofNat 64 80) 4 q → ¬ InRange (F + BitVec.ofNat 64 120) 8 q →
    st.data.dmem.get? q = d0.get? q
  words : ∀ i < 640, ¬ (128 ≤ i ∧ i < 136 ∨ 384 ≤ i ∧ i < 392 ∨ 512 ≤ i ∧ i < 540) →
    st.data.dmem.get? (pool + BitVec.ofNat 64 i) = d0.get? (pool + BitVec.ofNat 64 i)
  counter : WordAt st.data.dmem (pool + BitVec.ofNat 64 128) 8 0
  exited : WordAt st.data.dmem (pool + BitVec.ofNat 64 384) 8 0
  data : WordAt st.data.dmem (pool + BitVec.ofNat 64 512) 8 (F + BitVec.ofNat 64 320).toNat
  vtable : WordAt st.data.dmem (pool + BitVec.ofNat 64 520) 8 (addrOf gPowersVtableLabel).toNat
  tasks : WordAt st.data.dmem (pool + BitVec.ofNat 64 528) 8 t.toNat
  lock : WordAt st.data.dmem (pool + BitVec.ofNat 64 536) 4 1
  guard : WordAt st.data.dmem (F + BitVec.ofNat 64 120) 8 (pool + BitVec.ofNat 64 536).toNat

section
variable [Host] {k : Nat} {pool F base t : BitVec 64}

/-- **The publication**, with the pool between two dispatches. -/
theorem pub_run (hp : Placed code k) {s : Nat} (hs : s = 230 ∨ s = 233) {st : MachineState} (hpc : st.pc = Host.addrOf
    (k + s)) (hrsp : rspOf st.data = F)
    (hr15 : reg st.data .r15 = base) (hrbx : reg st.data .rbx = t) (hdf : st.data.df = false)
    (hfm : Mapped st.data.dmem F 2888) (hfn : NoWrap F 2888) (hpm : Mapped st.data.dmem pool 640)
        (hpn : NoWrap pool 640)
    (hsm : Mapped st.data.dmem (addrOf poolLabel) 12) (hsn : NoWrap (addrOf poolLabel) 12) (hgn : NoWrap
        (addrOf globalPanicCountLabel) 8)
    (h01 : Apart F 2888 pool 640) (h02 : Apart F 2888 (addrOf poolLabel) 12) (h03 : Apart F 2888
        (addrOf globalPanicCountLabel) 8)
    (h12 : Apart pool 640 (addrOf poolLabel) 12) (h13 : Apart pool 640 (addrOf globalPanicCountLabel) 8)
    (hw : WordAt st.data.dmem (addrOf poolLabel) 8 pool.toNat) (ho : WordAt st.data.dmem
        (addrOf poolLabel + BitVec.ofNat 64 8) 4 0)
    (hg : WordAt st.data.dmem (addrOf globalPanicCountLabel) 8 0) (hl : WordAt st.data.dmem
        (pool + BitVec.ofNat 64 536) 5 0) :
    Eventually (step1 Host.exe) (PubEnd k pool F base t st.data.dmem) st := by
  let env : Env := { Env.ofMachine st.data [(F, 2888), (pool, 640), (addrOf poolLabel, 12),
      (addrOf globalPanicCountLabel, 8)] with
    roRegions := [2, 3] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hfn⟩, ⟨hpm, hpn⟩, ⟨hsm, hsn⟩, ⟨hg.1, hgn⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact h01
      · exact h02
      · exact h03
    · rcases (show r' = 0 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact ProverX64V3Clmul.Trace.apart_symm h01
      · exact h12
      · exact h13
  have hz : ∀ i < 5, st.data.dmem.get? (pool + BitVec.ofNat 64 536 + BitVec.ofNat 64 i) = some 0 :=
      wordAt_zero_iff.mp hl
  have hL20 : env.load 2 0 8 = pool := by
    rw [eval_load (show WordAt env.mem0 (env.base 2 + BitVec.ofNat 64 0) 8 _ by rw [BitVec.add_zero]; exact hw),
        BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hL28 : env.load 2 8 4 = BitVec.ofNat 64 0 := eval_load ho
  have hL30 : env.load 3 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by
        show WordAt st.data.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
        rw [BitVec.add_zero]; exact hg)
  have hL536 : env.load 1 536 4 = BitVec.ofNat 64 0 :=
    eval_load (show WordAt st.data.dmem (pool + BitVec.ofNat 64 536) 4 0 from wordAt_zero_iff.mpr fun i hi ↦ hz i
        (by omega))
  have hL540 : env.load 1 540 1 = BitVec.ofNat 64 0 :=
    eval_load (show WordAt st.data.dmem (pool + BitVec.ofNat 64 540) 1 0 from wordAt_zero_iff.mpr fun i hi ↦ by
      have := hz (4 + i) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
      rwa [show 540 + i = 536 + (4 + i) by omega])
  have hm : Match env pubS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = F + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact hrsp
    · show env.load 2 0 8 = pool + BitVec.ofInt 64 0
      rw [hL20, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have bad : ∀ c ∈ pubBad, c.1.eval env ≠ c.2 := by
    intro c hc
    simp only [pubBad, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · simp only [SBool.eval, Sym.eval, hL28]; decide
    · simp only [SBool.eval, Sym.eval, hL30]; decide
    · simp only [SBool.eval, Sym.eval, hL540]; decide
    · simp only [SBool.eval, Sym.eval, hL536]; decide
  obtain ⟨lv, hw, hlv⟩ := pubLeaves hs
  refine walk_cases hp hw hwf (fun lf hlf ↦ retOk_of_isAt (hlv lf hlf).1) hpc hm fun lf hlf st6 h6 ↦ ?_
  obtain ⟨hm6, hcs6, hpc6⟩ := h6
  rcases (hlv lf hlf).2 with ⟨hst6, hsp6, h13', h15, hmem6, hwi6⟩ | ⟨c, hc, hcin⟩
  swap
  · exact absurd (mem_of_allOf hcs6 hcin) (bad c hc)
  rw [hst6] at hpc6
  have hb0 : env.regions[0]? = some (F, 2888) := rfl
  have hb1 : env.regions[1]? = some (pool, 640) := rfl
  have hw6 : ∀ {r c n sz : Nat} {b x : BitVec 64} {v : Sym}, env.regions[r]? = some (b, sz) → c + n ≤ sz →
      wroteAt r c n v lf.S.mem = true →
      v.eval env = x → x.toNat < 256 ^ n → WordAt st6.data.dmem (b + BitVec.ofNat 64 c) n x.toNat :=
          fun hb ho hw hv hx ↦ by
    subst hv
    exact wordAt_of_bytesAt_n (hm6.bytesAt_write hb ho (wroteAt_get hw)) hx
  have e8 : ∀ x : BitVec 64, x.toNat < 256 ^ 8 := fun x ↦ x.isLt
  refine .done _ ⟨hpc6, ?_, (hm6.regs _ _ h13').trans hL20, (hm6.regs _ _ h15).trans hr15, hm6.df.trans hdf,
      hm6.kept_ro hwf, fun q hq h80 h120 ↦ ?_,
    fun i hi hn ↦ ?_, hw6 (x := 0#64) (v := .lit 0) hb1 (by decide) (by rw [hmem6]; decide) rfl (by decide),
    hw6 (x := 0#64) (v := .lit 0) hb1 (by decide) (by rw [hmem6]; decide) rfl (by decide),
    hw6 (v := .ptr 0 320) hb1 (by decide) (by rw [hmem6]; decide) rfl (e8 _),
    hw6 (v := .label gPowersVtableLabel) hb1 (by decide) (by rw [hmem6]; decide) rfl (e8 _),
    hw6 (v := .reg .rbx) hb1 (by decide) (by rw [hmem6]; decide) hrbx (e8 _),
    hw6 (x := 1#64) (v := .lit 1) hb1 (by decide) (by rw [hmem6]; decide) rfl (by decide),
    hw6 (v := .bin .add .W64 (.load 2 0 8) (.lit 536)) hb0 (by decide) (by rw [hmem6]; decide) ?_ (e8 _)⟩
  · refine (hm6.regs _ _ hsp6).trans ?_
    show F + BitVec.ofInt 64 0 = F
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
  · by_cases hf : InRange F 2888 q
    · obtain ⟨i, hi, rfl⟩ := inRange_eq hf
      refine region_byte hm6 hb0 hi ?_
      rw [hmem6]
      have n80 : ¬ (80 ≤ i ∧ i < 84) := fun hx ↦ h80 (by
        rw [show i = 80 + (i - 80) by omega, ← add_ofNat_add]; exact inR _ (by omega))
      have n120 : ¬ (120 ≤ i ∧ i < 128) := fun hx ↦ h120 (by
        rw [show i = 120 + (i - 120) by omega, ← add_ofNat_add]; exact inR _ (by omega))
      simp only [pubW, findWrite]
      simp [show ¬ (80 ≤ i ∧ i < 80 + 4) by omega, show ¬ (120 ≤ i ∧ i < 120 + 8) by omega]
    · exact get?_of_unwritten hm6 hwf hwi6 fun r hr b sz hb hin ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hb0] at hb; cases hb; exact hf hin
        · rw [hb1] at hb; cases hb; exact hq hin
  · refine region_byte hm6 hb1 hi ?_
    rw [hmem6]
    simp only [pubW, findWrite]
    simp [show ¬ (384 ≤ i ∧ i < 384 + 8) by omega, show ¬ (128 ≤ i ∧ i < 128 + 8) by omega, show ¬ (528 ≤ i ∧
        i < 528 + 8) by omega,
      show ¬ (520 ≤ i ∧ i < 520 + 8) by omega, show ¬ (512 ≤ i ∧ i < 512 + 8) by omega, show ¬ (536 ≤ i ∧
          i < 536 + 4) by omega]
  · show BinOp.apply .add .W64 (env.load 2 0 8) (BitVec.ofNat 64 536) = _
    rw [hL20]
    simp only [BinOp.apply, low_W64, ext_W64]

end

/-! ## The opening -/

section
variable [Host] {k : Nat} {rt rt₀ : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **A word of a cut** in memory. -/
theorem word_at {m : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {rel : Option (BitVec 64 → Prop)}
        (hA : At2 k m fsz Out H A P g st rel) {r o : Nat} {v : Sym}
    (hw : (⟨r, o, 8, v⟩ : Write) ∈ A.words) {b x : BitVec 64} (hb : (A.envAt k g st.data).base r = b) (hv : v.eval
        (A.envAt k g st.data) = x) :
    WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 x.toNat := by
  subst hb hv
  refine wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
  have := hA.m.known _ hw i hi
  rw [add_ofNat_add, ← ProverAsm.Commit.X64.Keep.byteOf_digit]
  exact this

/-- The pool's 640 bytes and the statics that the publication reads. -/
theorem pool_pb (hT : 2 ≤ T) {q : BitVec 64} (hq : InRange pool poolBytes q) :
    PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q :=
  .inl (.inl ⟨hT, .inl hq⟩)

theorem inFrag_of (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : InRange (rspOf m0) 2888 q) :
    Fragment.InFrag m0 2888 q := by
  rw [h.frame.inFrag_iff]
  have := (Sym.inRange_iff h.frame.2.1).mp hq
  omega

/-- **The publication**, from the cut. -/
theorem pub_walk (hp : Placed code k) {s : Nat} (hs : s = 230 ∨ s = 233) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell
    tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hT : 2 ≤ T)
    (hA : AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 cP (PD rt S σ0 T k tb
        (tb + addrOf inTaskDtpoffLabel) m0) g st)
    {σ' : RtState} (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ' st.data) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (PubEnd k pool (rspOf m0) (g 22) (tasksS.eval (cP.envAt k g st.data)) st.data.dmem)
        ⟨st.data, Host.addrOf (k + s)⟩ := by
  have hF := h.frame
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hrs : cP.rs[0]? = some (17, 2888 + 8) := rfl
  have PP := h.2.2.2.2.1.1.2.1 hT
  have hpb : ∀ {q}, InRange pool poolBytes q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := pool_pb hT
  have hps : ∀ {q}, InRange (addrOf poolLabel) poolStaticBytes q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q :=
      fun hq ↦ .inl (.inr (.inr (.inl hq)))
  have hpg : ∀ {q}, InRange (addrOf globalPanicCountLabel) 8 q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q :=
    fun hq ↦ .inl (.inr (.inr (.inr (.inr hq))))
  have hsome : ∀ {q}, PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → (st.data.dmem.get? q).isSome := fun hq ↦ by
    rw [hr.poolAt h hT hq]; exact pool_mapped h hT hq
  have w0 : ∀ {b : BitVec 64} {n v : Nat}, WordAt m0.dmem b n v → (∀ i < n,
      PoolBytes σ0 T pool wp cell sc.tbs m0.dmem (b + BitVec.ofNat 64 i)) →
      WordAt st.data.dmem b n v := fun hw hx ↦ hw.of_agree fun i hi ↦ hr.poolAt h hT (hx i hi)
  have hidle := hr.idle h hT
  have apart : ∀ {x y : BitVec 64} {u v : Nat}, 0 < u → 0 < v → (∀ q, InRange x u q → ¬ InRange y v q) →
      Apart x u y v :=
    fun h1 h2 hx ↦ ProverX64V3Clmul.Trace.apart_of_not_inRange h1 h2 fun i hi hin ↦ hx _ hin (inR _ hi)
  have hpnw : NoWrap pool 640 := PP.pool.2.2.2.1
  have hgn : NoWrap (addrOf globalPanicCountLabel) 8 := (lab_ok h hS8 (q := (globalPanicCountLabel, 82, 8))
      (by decide)).1
  have hst := fun {q} hq hx ↦ (h.frame.sharedApart.1 q ⟨hT, .inl hq⟩ hx)
  refine pub_run hp hs (st := ⟨st.data, Host.addrOf (k + s)⟩) rfl ((hA.m.regs .rsp (.ptr 0 8) rfl).trans ?_)
      (hA.m.regs .r15 (.var 22) rfl) (hA.m.regs .rbx tasksS rfl) hdf
    (fun i hi ↦ (hr.inFrag h hS8 (inFrag_of h (inR _ hi))).2.2) hfn
    (fun i hi ↦ hsome (hpb (inR _ hi))) hpnw (fun i hi ↦ hsome (hps (inR _ hi))) hF.sharedApart.2.2.1 hgn
    (apart (by decide) (by decide) fun q h1 h2 ↦ (pool_byte h (hpb h2)).2.2.1 (inFrag_of h h1))
    (apart (by decide) (by decide) fun q h1 h2 ↦ (pool_byte h (hps h2)).2.2.1 (inFrag_of h h1))
    (apart (by decide) (by decide) fun q h1 h2 ↦ (pool_byte h (hpg h2)).2.2.1 (inFrag_of h h1))
    (apart (by decide) (by decide) fun q h1 h2 ↦ hst h1 (.inr (.inl h2)))
    (apart (by decide) (by decide) fun q h1 h2 ↦ hst h1 (.inr (.inr (.inr h2))))
    (w0 PP.pool.1 fun i hi ↦ hps (inR _ (by unfold poolStaticBytes; omega)))
    (w0 (b := addrOf poolLabel + BitVec.ofNat 64 8) PP.pool.2.1 fun i hi ↦ hps
        (by rw [add_ofNat_add]; exact inR _ (by unfold poolStaticBytes; omega)))
    (w0 (h.2.2.2.2.1.1.2.2.2.2.2.2.2.2) fun i hi ↦ hpg (inR _ hi)) hidle.lock
  refine (eval_ptr (Fragment.region0 hA hrs st.data) 8).trans ?_
  rw [Fragment.fragBase_add m0 (Nat.le_refl 8)]
  exact BitVec.add_zero _

section
variable {o : MachineState} {t : BitVec 64} {σ' : RtState} (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a m0) (hT : 2 ≤ T)
  (R : PubEnd k pool (rspOf m0) (g 22) t st.data.dmem o)
include h R

/-- The publication writes only the pool and the frame. -/
theorem pub_off {q : BitVec 64} (h1 : ¬ InRange pool poolBytes q) (h2 : ¬ Fragment.InFrag m0 2888 q) :
    o.data.dmem.get? q = st.data.dmem.get? q :=
  R.off q h1 (fun hx ↦ h2 (inFrag_of h (BarFix.sub hx (by decide) (by decide)))) fun hx ↦ h2 (inFrag_of h
      (BarFix.sub hx (by decide) (by decide)))

include hT

theorem pub_fixed (hS8 : 8 ≤ S) (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ' st.data) {q : BitVec 64}
    (hq : DispatchStatics cell q ∨ ThreadRo q ∨ InRange (addrOf gPowersVtableLabel) (vtableCall + 8) q ∨ InRange
        (addrOf gPowersConst) 16 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q) : o.data.dmem.get? q = m0.dmem.get? q := by
  have PP := h.2.2.2.2.1.1.2.1 hT
  have fx : ∀ {q}, ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange
      (tb + addrOf inTaskDtpoffLabel) 1 q →
      (m0.dmem.get? q).isSome → ¬ InRange pool poolBytes q → o.data.dmem.get? q = m0.dmem.get? q := fun h1 h2 h3 ↦
    (pub_off h R h3 h1.2.2.1).trans (hr.fixedAt h1 h2)
  have statP : DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q →
      o.data.dmem.get? q = m0.dmem.get? q := fun hq ↦ by
    have hb : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := .inl (.inr (by
      rcases hq with (hq | hq | hq) | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr hq))))
    have hx := pool_byte h hb
    exact fx ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩ (pool_mapped h hT hb) fun hin ↦
      hq.elim (PP.statics q ⟨hT, .inl hin⟩).1 (PP.statics q ⟨hT, .inl hin⟩).2
  rcases hq with hq | hq | hq | hq | hq
  · exact statP (.inl hq)
  · have hx := ro_byte h hT hq
    exact fx ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩ hx.2.2.2.2 fun hp ↦ ((h.2.2.2.2.1.2.2.2 hT).2.2 q hq).1 ⟨hT, .inl hp⟩
  · have hvm : (addrOf gPowersVtableLabel, vtableCall + 8) ∈ ProverAsm.Statement.vtableRegions buildVtables :=
      List.mem_map_of_mem (f := fun v : Label × Nat ↦ (addrOf v.1, v.2)) (jobVtable_mem (v := (gPowersVtableLabel,
          gPowersTrampoline)) List.mem_cons_self)
    have hb := back_byte h hS8 (r := (addrOf gPowersVtableLabel, vtableCall + 8)) (List.mem_append_left _
        (List.mem_append_left _ hvm)) hq
    have hs := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (addrOf gPowersVtableLabel, vtableCall + 8)
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hvm)))
    exact fx hb.1 (BarFix.mapped hs.1 hq) fun hx ↦ hb.2 (pool_pb hT hx)
  · have hb := back_byte h hS8 (r := (addrOf gPowersConst, 16)) (List.mem_append_right _ (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self))) hq
    exact fx hb.1 ((const_facts h).1 q hq) fun hx ↦ hb.2 (pool_pb hT hx)
  · exact statP (.inr hq)

theorem pub_since (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ' st.data) :
    CallSince T pool wp a.taken σ0 sc.lines m0.dmem σ' sc.lines o.data.dmem := by
  have PP := h.2.2.2.2.1.1.2.1 hT
  refine (hr.since h hT).trans (CallSince.write R.kept PP.pool.2.2.2.2.2.2.2.2.2.2.1 fun q hq ↦ ?_)
  rcases hq with hq | hq
  · obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    rw [add_ofNat_add]
    exact R.words _ (by unfold poolWorkers; omega) (by unfold poolWorkers; omega)
  · exact pub_off h R (fun hx ↦ Fragment.not_apart PP.pool.2.2.2.1 PP.pool.2.2.2.2.2.2.2.2.2.2.1 hx hq PP.workers)
      (pool_byte h (.inl (.inl ⟨hT, .inr (.inl hq)⟩))).2.2.1

theorem pub_rt (hS8 : 8 ≤ S) (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ' st.data) :
    RtAt rt σ' o.data.dmem ∧ TlsScratch σ' T sc.tbs sc.off sc.lines o.data.dmem := by
  have hF := h.frame
  have hW : SameOutside st.data.dmem o.data.dmem fun q ↦ InRange pool poolBytes q ∨ Fragment.InFrag m0 2888 q :=
      fun q hq ↦
    pub_off h R (fun hx ↦ hq (.inl hx)) fun hx ↦ hq (.inr hx)
  refine ⟨RtAt.of_same hr.rt R.kept hW (fun q hq ho ↦ hq.elim (fun hq ↦ ?_) fun hq ↦ (hr.inFrag h hS8 hq).1 ho)
    fun l hl i hi hq ↦ hq.elim (fun hq ↦ (pool_byte h (pool_pb hT hq)).2.2.2.2.1 l hl i hi
        (BarFix.self _)) fun hq ↦ hF.gotApart l hl i hi hq,
    ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside (hr.tls h) R.kept hW fun i hi q hq hin ↦ hin.elim
      (fun hx ↦ (pool_byte h (pool_pb hT hx)).2.2.2.2.2.1 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
          List.mem_cons_self⟩, hq⟩)
      (cell_byte h hi hq).2.2.1⟩
  exact (hr.own q ho).elim (pool_byte h (pool_pb hT hq)).1 fun hu ↦ unm_none hu (pool_mapped h hT (pool_pb hT hq))

/-- A word of the cut in the frame past the slots that the publication writes. -/
theorem pub_frame (hA : AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 cP (PD rt S σ0 T k tb
    (tb + addrOf inTaskDtpoffLabel) m0) g st)
    {c : Nat} {v : Sym} {x : BitVec 64} (hw : (⟨0, c + 8, 8, v⟩ : Write) ∈ cP.words) (h1 : 128 ≤ c) (h2 : c + 8 ≤ 2888)
    (hv : v.eval (cP.envAt k g st.data) = x) : WordAt o.data.dmem (rspOf m0 + BitVec.ofNat 64 c) 8 x.toNat := by
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have := word_at hA hw (ProverAsm.Commit.X64.Keep.base0 hA rfl st.data) hv
  rw [Fragment.fragBase_add m0 (by omega), Nat.add_sub_cancel] at this
  have e : ∀ {x}, x < 2888 → (rspOf m0 + BitVec.ofNat 64 x).toNat = (rspOf m0).toNat + x :=
      fun hx ↦ toNat_add_ofNat _ _ (by omega)
  refine this.of_agree fun i hi ↦ ?_
  rw [add_ofNat_add]
  have ei := e (x := c + i) (by omega)
  refine R.off _ (fun hx ↦ (pool_byte h (pool_pb hT hx)).2.2.1 (inFrag_of h (inR _ (by omega))))
      (fun hx ↦ ?_) fun hx ↦ ?_
  · rw [Sym.inRange_iff (by rw [e (by omega)]; omega), e (by omega)] at hx
    omega
  · rw [Sym.inRange_iff (by rw [e (by omega)]; omega), e (by omega)] at hx
    omega

end

/-- **The publication reaches the opening**, with two threads or more, from the test of `POOL` or from the instruction
after it. -/
theorem pub_open (hp : Placed code k) {s : Nat} (hs : s = 230 ∨ s = 233) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell
    tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hT : 2 ≤ T)
    (hA : AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 cP (PD rt S σ0 T k tb
        (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun o ↦ ∃ σ', Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ' st.data ∧
      AtOpen k rt σ0 T pool wp cell sc a m0 σ' (g 22) (nOf g) o ∧
      ∃ t, PubEnd k pool (rspOf m0) (g 22) t st.data.dmem o) ⟨st.data, Host.addrOf (k + s)⟩ := by
  obtain ⟨⟨⟨hB, σ', hr, hbuf⟩, -⟩, -, -⟩ := id hA.p
  have hn61 : (g 26).toNat < 2 ^ 61 := hB.2.2.2.2.2.1
  refine (pub_walk hp hs h hS8 hT hA hr hB.1).mono fun o R ↦ ⟨σ', hr, ?_, _, R⟩
  have hidle := hr.idle h hT
  have hb0 : ∀ o : Nat, 8 ≤ o → (Sym.ptr 0 (o : Int)).eval (cP.envAt k g st.data) = rspOf m0 + BitVec.ofNat 64
      (o - 8) := fun o ho ↦ by
    rw [eval_ptr (Fragment.region0 hA rfl st.data) o, Fragment.fragBase_add m0 ho]
  have wP : ∀ {c n v : Nat}, c + n ≤ 640 → (∀ i < n, ¬ (128 ≤ c + i ∧ c + i < 136 ∨ 384 ≤ c + i ∧ c + i < 392 ∨
      512 ≤ c + i ∧ c + i < 540)) →
      WordAt st.data.dmem (pool + BitVec.ofNat 64 c) n v → WordAt o.data.dmem (pool + BitVec.ofNat 64 c) n v :=
          fun h1 h2 hw ↦
    hw.of_agree fun i hi ↦ by rw [add_ofNat_add]; exact R.words _ (by omega) (h2 i hi)
  have wF := fun {c v x} hw h1 h2 hv ↦ pub_frame h hT R hA (c := c) (v := v) (x := x) hw h1 h2 hv
  obtain ⟨hrt, htls⟩ := pub_rt h hT R hS8 hr
  obtain ⟨v, hv, hclosed⟩ := hidle.closed
  have hmut : ∀ {c n : Nat}, 540 ≤ c → c + n ≤ 576 → WordAt st.data.dmem (pool + BitVec.ofNat 64 c) n 0 →
      WordAt o.data.dmem (pool + BitVec.ofNat 64 c) n 0 := fun h1 h2 hw ↦ wP (by omega) (fun i hi ↦ by omega) hw
  exact {
    pc := R.pc
    rsp := R.rsp
    df := R.df
    r13 := R.r13
    r15 := R.r15
    rt := hrt
    tls := htls
    since := pub_since h hT R hr
    live := fun b hb _ _ ↦ hr.live b hb
    fixed := fun q hq ↦ pub_fixed h hT R hS8 hr (by
      rcases hq with hq | hq | hq | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl hq))))
    workers := wP (by decide) (by unfold poolWorkers; omega) hidle.workers
    len := wP (by decide) (by unfold poolWorkersLen; omega) hidle.len
    shut := ⟨v, hv, wP (by decide) (by unfold poolEntry; omega) hclosed⟩
    data := R.data
    vtable := R.vtable
    tasks := by
      have := R.tasks
      have e : nTasks ((cP.envAt k g st.data).vars 26).toNat % 2 ^ 64 = nTasks (nOf g) := Nat.mod_eq_of_lt
          (Nat.lt_trans (nTasks_le hn61) (by decide))
      rw [tasksS_eval (env := cP.envAt k g st.data) hn61, BitVec.toNat_ofNat, e] at this
      exact this
    counter := R.counter
    exited := R.exited
    env := wF (c := 320) (v := .ptr 0 2200) (by decide) (by decide) (by decide) (hb0 2200 (by decide))
    pair := by
      have := wF (c := 2200) (v := .ptr 0 1352) (by decide) (by decide) (by decide) (hb0 1352 (by decide))
      rwa [show pairA (rspOf m0) + 8#64 = rspOf m0 + BitVec.ofNat 64 2200 from add_ofNat_add _ 2192 8]
    view := by
      have h1 := wF (c := 1344) (v := .var 22) (by decide) (by decide) (by decide) rfl
      have h2 := wF (c := 1352) (v := .lit 4096) (x := BitVec.ofNat 64 4096) (by decide) (by decide) (by decide) rfl
      rw [show (BitVec.ofNat 64 4096).toNat = 4096 by decide] at h2
      have h3 := wF (c := 1360) (v := .var 26) (by decide) (by decide) (by decide) rfl
      refine ⟨h1, ?_, ?_⟩
      · rw [show viewA (rspOf m0) + 8#64 = rspOf m0 + BitVec.ofNat 64 1352 from add_ofNat_add _ 1344 8]
        exact h2
      · rw [show viewA (rspOf m0) + 16#64 = rspOf m0 + BitVec.ofNat 64 1360 from add_ofNat_add _ 1344 16]
        exact h3
    lock := R.lock
    poison := hmut (by decide) (by decide) (wordAt_zero_iff.mpr fun i hi ↦ by
      have := wordAt_zero_iff.mp hidle.lock (4 + i) (by omega)
      rw [add_ofNat_add] at this ⊢
      rw [show 540 + i = poolDispatchLock + (4 + i) by unfold poolDispatchLock; omega]
      exact this)
    mutex := hmut (by decide) (by decide) hidle.panicLock
    payload := hmut (by decide) (by decide) hidle.payload
    guard := R.guard
    panic := fun q hq ↦ pub_fixed h hT R hS8 hr (.inr (.inr (.inr (.inr hq))))
    buf := hbuf.imp (fun h0 ↦ by rw [nOf, h0]; rfl) fun hf ↦ freshK_step hf hf.1 fun i hi ↦ R.kept _ (hf.2.2.1 i hi) }

end

end

#guard_axioms ProverAsm.Layout.X64.Build.D1.pub_open

end ProverAsm.Layout.X64.Build.D1
