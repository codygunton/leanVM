module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Walks
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.InnerLoop
public import ProverX64V3Clmul.KeccakGkr.Skip.Entry
public import ProverAsm.Bus.X64.LayoutTables.Pair.Frame

/-!
# `Round::add` outside its inner loop: the state (x86-64)

- `AP`: the precondition of `AddSpecR`, by name.
- `addBase m`: RSP after the prologue, `32`-aligned, between `4792` and `4808` bytes below the entry's RSP.
- `Since`: memory since the entry, changed only on the function's stack; RSP, RBP, the pushes.
- `Base`: `Since` and the frame's words that hold one value from the outer loop's head to the end (`fwords`, the
  sources, the broadcast constants), all at offsets `Fix`; `Base.step`: a step that writes no such byte.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE ProverX64V3Clmul.KeccakGkr.RoundAdd
open ProverAsm.Statement.Commit
open ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.Field.Powers (F192At)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift MemsetR walk_dfR)
open ProverX64V3Clmul.Runtime (keepsOff wroteAt keepsOff_none wroteAt_get)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten eval_load wordAt_of_bytesAt)

@[expose] public section

/-- The precondition of `AddSpecR`. -/
structure AP [Kraken.Labels] (Rd Wr : BitVec 64 → Prop) (S : Nat) (A : Args) (F : PowerField) (tb : ℕ → ℕ → Limbs)
    (a c : ℕ → ℕ) (t : Fin 4 → ℕ → ℕ) (sums : Fin 8 → ℕ → ℕ) (eq : F192) (m : MachineData) : Prop where
  stk : StackOk m (S + addFrame)
  df : m.df = false
  al : (rspOf m).toNat % 16 = 8
  got : GotAt m (S + addFrame) [] ["memset"]
  rdi : reg m .rdi = A.rd
  rsi : reg m .rsi = A.sp
  rdx : reg m .rdx = A.rows
  rcx : reg m .rcx = A.ep
  w32 : WordAt m.dmem (A.rd + 32#64) 8 A.wp.toNat
  w40 : WordAt m.dmem (A.rd + 40#64) 8 (9 * width)
  w56 : WordAt m.dmem (A.rd + 56#64) 8 A.cp.toNat
  w64 : WordAt m.dmem (A.rd + 64#64) 8 (3 * width)
  w72 : WordAt m.dmem (A.rd + 72#64) 8 A.fp.toNat
  wa : WordsAt m.dmem A.wp (9 * width) a
  wc : WordsAt m.dmem A.cp (3 * width) c
  f8 : WordAt m.dmem (A.fp + 8#64) 8 A.tbp.toNat
  f16 : WordAt m.dmem (A.fp + 16#64) 8 24
  fmd : WordsAt m.dmem (A.fp + 48#64) 3 F.modulus
  fb2 : WordAt m.dmem (A.fp + 88#64) 8 (F.barrett 2)
  ftb : WordsAt m.dmem A.tbp (3 * 256 * 24) (fun n ↦ (tb (n / 768) (n % 768 / 3) (n % 3)).toNat)
  lmd : ∀ k < 3, F.modulus k < 2 ^ 64
  lb2 : F.barrett 2 < 2 ^ 64
  rows : ∀ i : Fin 4, WordAt m.dmem (A.rows + BitVec.ofNat 64 (16 * i.val)) 8 (A.tp i).toNat ∧
    WordAt m.dmem (A.rows + BitVec.ofNat 64 (16 * i.val + 8)) 8 (3 * width) ∧ WordsAt m.dmem (A.tp i) (3 * width) (t i)
  eq : F192At m.dmem A.ep eq
  src : ∀ i < 12, (addrOf (srcLabels.getD i "")).toNat % 32 = 0 ∧
    WordsAt m.dmem (addrOf (srcLabels.getD i "")) 4 fun w ↦ (srcWords.getD i []).getD w 0
  sums : WordsAt m.dmem A.sp 72 (fun n ↦ sums (⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩) (n % 9))
  rs : ∀ r ∈ A.reads, Apart A.sp 576 r.1 r.2 ∧ NoWrap r.1 r.2 ∧ Mapped m.dmem r.1 r.2
  off : ∀ r ∈ (A.sp, 576) :: A.reads, Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 (S + addFrame)) (S + addFrame + 8)
  hRd : ∀ r ∈ (A.sp, 576) :: A.reads, ∀ q, InRange r.1 r.2 q → Rd q
  hWr : ∀ q, InRange A.sp 576 q → Wr q
  hSt : ∀ q, scratchRet m (S + addFrame) q → Rd q ∧ Wr q
  hGot : ∀ q, InRange (gotAddr "memset") 8 q → Rd q

/-- RSP after the prologue. -/
def addBase (m : MachineData) : BitVec 64 := ((rspOf m - 48#64) &&& BitVec.ofNat 64 maskS) - 4736#64

/-- The pushes' offsets from `48` below the entry's RSP. -/
def pushL : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)]

/-- **Memory since the entry** `m0`, `S'` bytes of stack: changed only there; the pushes, RBP. -/
structure Since (S' : Nat) (m0 d : MachineData) : Prop where
  same : ∀ p : BitVec 64, ¬ ((rspOf m0).toNat - S' ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat) →
    d.dmem.get? p = m0.dmem.get? p
  kept : Kept m0.dmem d.dmem
  rsp : rspOf d = addBase m0
  rbp : reg d .rbp = rspOf m0 - 8#64
  df : d.df = false
  push : ∀ q ∈ pushL, WordAt d.dmem (rspOf m0 - 48#64 + BitVec.ofNat 64 q.2) 8 (reg m0 q.1).toNat

/-- The frame offsets whose bytes are fixed from the outer loop's head on. -/
def Fix (o : Nat) : Prop := (24 ≤ o ∧ o < 112) ∨ (656 ≤ o ∧ o < 1056) ∨ (4192 ≤ o ∧ o < 4320)

/-- The frame's fixed words. -/
def fwords (A : Args) : List (Nat × BitVec 64) :=
  [(24, A.fp), (32, A.ep), (40, A.sp), (48, A.tp 3), (56, A.tp 2), (64, A.tp 1), (72, A.tp 0), (80, A.wp + 76800#64),
    (88, A.wp + 38400#64), (96, A.cp), (104, A.wp)]

/-- **The state from the outer loop's head on.** -/
structure Base (S' : Nat) (A : Args) (F : PowerField) (m0 d : MachineData) : Prop extends Since S' m0 d where
  fw : ∀ p ∈ fwords A, WordAt d.dmem (addBase m0 + BitVec.ofNat 64 p.1) 8 p.2.toNat
  srcs : ∀ i < 50, WordAt d.dmem (addBase m0 + BitVec.ofNat 64 (656 + 8 * i)) 8 (srcStack.getD i 0)
  b2 : ∀ q < 4, WordAt d.dmem (addBase m0 + BitVec.ofNat 64 (b2Off + 8 * q)) 8 (F.barrett 2)
  md : ∀ k < 3, ∀ q < 4, WordAt d.dmem (addBase m0 + BitVec.ofNat 64 (mdOff k + 8 * q)) 8 (F.modulus k)

/-- An environment: the region `f` writable, the regions `rs` read-only. -/
abbrev fE (m : MachineData) (f : BitVec 64 × Nat) (rs : List (BitVec 64 × Nat)) (ro : List Nat)
    (ret : BitVec 64 := 0) (vars : Nat → BitVec 64 := fun _ ↦ 0) : Env :=
  { Env.ofMachine m (f :: rs) vars ret with roRegions := ro }

/-- A read region of a walk. -/
structure RReg (Rd : BitVec 64 → Prop) (m : MachineData) (f r : BitVec 64 × Nat) : Prop where
  map : Mapped m.dmem r.1 r.2
  nw : NoWrap r.1 r.2
  ap : Apart f.1 f.2 r.1 r.2
  rd : ∀ i < r.2, Rd (r.1 + BitVec.ofNat 64 i)

end

public section

theorem addF (S : Nat) : S + addFrame = S + 4816 := rfl

theorem addBase_toNat {m : MachineData} (h : 4816 ≤ (rspOf m).toNat) (hal : (rspOf m).toNat % 16 = 8) :
    (addBase m).toNat % 32 = 0 ∧ (addBase m).toNat + 4792 ≤ (rspOf m).toNat ∧
      (rspOf m).toNat ≤ (addBase m).toNat + 4808 := by
  have h48 : (rspOf m - 48#64).toNat = (rspOf m).toNat - 48 := by bv_omega
  have hm := Skip.toNat_and_m32 (rspOf m - 48#64)
  rw [h48] at hm
  have hf : (addBase m).toNat = (rspOf m).toNat - 48 - ((rspOf m).toNat - 48) % 32 - 4736 := by
    unfold addBase
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 4736 ≤ _; rw [hm]; omega), hm]
    simp
  omega

section
variable {f : BitVec 64 × Nat} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {vars : Nat → BitVec 64}
  {m : MachineData} {Rd Wr : BitVec 64 → Prop}

theorem fE_wf (hm : Mapped m.dmem f.1 f.2) (hn : NoWrap f.1 f.2) (hrs : ∀ r ∈ rs, RReg Rd m f r)
    (hro : ∀ j < rs.length, j + 1 ∈ ro) : (fE m f rs ro ret vars).WFRo := by
  have hget : ∀ {i : Nat} {b : BitVec 64} {n : Nat}, (f :: rs)[i]? = some (b, n) →
      (i = 0 ∧ f = (b, n)) ∨ (i ≠ 0 ∧ i - 1 < rs.length ∧ (b, n) ∈ rs) := by
    intro i b n hi
    cases i with
    | zero => exact .inl ⟨rfl, Option.some.inj hi⟩
    | succ i' => exact .inr ⟨by omega, (List.getElem?_eq_some_iff.mp (show rs[i']? = _ from hi)).1, List.mem_of_getElem? (show rs[i']? = _ from hi)⟩
  refine ⟨fun i b n hi ↦ ?_, fun i b n hi ↦ ?_, fun i i' b b' n n' hr hne hi hi' ↦ ?_⟩
  · rcases hget hi with ⟨-, rfl⟩ | ⟨-, -, he⟩
    · exact hn
    · exact (hrs _ he).nw
  · rcases hget hi with ⟨-, rfl⟩ | ⟨-, -, he⟩
    · exact hm
    · exact (hrs _ he).map
  · rcases hget hi with ⟨rfl, rfl⟩ | ⟨h0, hlt, -⟩
    · rcases hget hi' with ⟨rfl, -⟩ | ⟨-, -, he⟩
      · exact absurd rfl hne
      · exact (hrs _ he).ap
    · exact absurd (by have := hro _ hlt; rwa [Nat.sub_add_cancel (by omega)] at this) hr

theorem fE_in (hf : ∀ i < f.2, Rd (f.1 + BitVec.ofNat 64 i) ∧ Wr (f.1 + BitVec.ofNat 64 i))
    (hrs : ∀ r ∈ rs, RReg Rd m f r) (hro : ∀ j < rs.length, j + 1 ∈ ro) : EnvIn Rd Wr (fE m f rs ro ret vars) := by
  intro r b n hr i hi
  cases r with
  | zero => cases hr; exact ⟨(hf i hi).1, fun _ ↦ (hf i hi).2⟩
  | succ r' =>
    have hr : rs[r']? = some (b, n) := hr
    exact ⟨(hrs _ (List.mem_of_getElem? hr)).rd i hi, fun h ↦ absurd (hro r' (List.getElem?_eq_some_iff.mp hr).1) h⟩

/-- What a walk that writes region `0` at the offsets `ws` leaves. -/
theorem fE_same [Kraken.Labels] {b : BitVec 64} {N : Nat} {S : SState} {m' : MachineData} {ws : List (Nat × Nat)}
    (hm : Match (fE m (b, N) rs ro ret vars) S m') (hwf : (fE m (b, N) rs ro ret vars).WFRo) (hw : writesIn [0] S = true)
    (hk : keepsOff 0 N ws S.mem = true) :
    SameOutside m.dmem m'.dmem fun p ↦ ∃ o < N, p = b + BitVec.ofNat 64 o ∧ ∃ ab ∈ ws, ab.1 ≤ o ∧ o < ab.2 := by
  intro p hp
  by_cases hin : InRange b N p
  · obtain ⟨o, ho, rfl⟩ := Skip.eq_add_of_inRange hin
    have := hm.mem 0 b N rfl o ho
    unfold memByte at this
    rwa [keepsOff_none hk ho fun ab hab h ↦ hp ⟨o, ho, rfl, ab, hab, h⟩] at this
  · exact get?_of_unwritten hm hwf hw fun r hr b' sz hb h ↦ by
      rw [List.mem_singleton] at hr; subst hr; cases hb; exact hin h

/-- A word that a walk writes in region `0`. -/
theorem put_word [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData} {b : BitVec 64} {N : Nat} (hm : Match env S m')
    (hb : env.regions[0]? = some (b, N)) {ws : List (Nat × Sym)} (h : putsW ws S = true) {p : Nat × Sym} (hp : p ∈ ws)
    (hN : p.1 + 8 ≤ N) : WordAt m'.dmem (b + BitVec.ofNat 64 p.1) 8 (p.2.eval env).toNat :=
  wordAt_of_bytesAt (hm.bytesAt_write hb hN (wroteAt_get (List.all_eq_true.mp h p hp)))

theorem regs_get [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m') {rs : List (Reg64 × Sym)}
    (h : regsAre rs S = true) {p : Reg64 × Sym} (hp : p ∈ rs) : reg m' p.1 = p.2.eval env :=
  hm.regs _ _ (of_decide_eq_true (List.all_eq_true.mp h p hp))

theorem lookup_mem {r : Reg64} {v : Sym} {l : List (Reg64 × Sym)} (h : l.lookup r = some v) : (r, v) ∈ l :=
  lookup_of_allOf (P := fun a b ↦ (a, b) ∈ l) (fun _ _ ↦ Reg64.eq_of_beq) (allOf_of_forall fun _ hx ↦ hx) h

/-- The register `r`'s value by its entry of the list. -/
theorem reg_at [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m') {rs : List (Reg64 × Sym)}
    (h : regsAre rs S = true) {r : Reg64} {v : Sym} (hl : rs.lookup r = some v) : reg m' r = v.eval env :=
  regs_get hm h (p := (r, v)) (lookup_mem hl)

theorem keep_get [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m') {rs : List Reg64}
    (h : keepRs rs S = true) {r : Reg64} (hr : r ∈ rs) : reg m' r = env.regs r :=
  hm.regs _ _ (of_decide_eq_true (List.all_eq_true.mp h r hr))

end

/-! ## The state's steps -/

section
variable [Kraken.Labels] {Rd Wr : BitVec 64 → Prop} {S : Nat} {A : Args} {F : PowerField} {tb : ℕ → ℕ → Limbs} {a c : ℕ → ℕ}
  {t : Fin 4 → ℕ → ℕ} {sums : Fin 8 → ℕ → ℕ} {eq : F192} {m0 d d' : MachineData}

theorem AP.of (h : AddPre S A F tb a c t sums eq m0) (h1 : ∀ r ∈ (A.sp, 576) :: A.reads, ∀ q, InRange r.1 r.2 q → Rd q)
    (h2 : ∀ q, InRange A.sp 576 q → Wr q) (h3 : ∀ q, scratchRet m0 (S + addFrame) q → Rd q ∧ Wr q)
    (h4 : ∀ q, InRange (gotAddr "memset") 8 q → Rd q) : AP Rd Wr S A F tb a c t sums eq m0 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, ⟨q1, q2, q3, q4, q5, q6, q7⟩, p17, p18, p19, p20,
    p21, p22⟩ := h
  have w := fun {a n} ↦ ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt (d := m0.dmem) (a := a) (n := n)
  exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, w p9, w p10, w p11, w p12, w p13, p14, p15, w q1, w q2, q3, q4, q5, q6, q7,
    fun i ↦ ⟨w (p17 i).1, w (p17 i).2.1, (p17 i).2.2⟩, p18, p19, p20, p21, p22, h1, h2, h3, h4⟩

variable (P : AP Rd Wr S A F tb a c t sums eq m0)
include P

theorem AP.geo : S + 4816 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ (addBase m0).toNat % 32 = 0 ∧
    (addBase m0).toNat + 4792 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat ≤ (addBase m0).toNat + 4808 := by
  have h1 := P.stk.1
  have h2 := P.stk.2.1
  rw [addF] at h1
  exact ⟨h1, h2, addBase_toNat (by omega) P.al⟩

/-- A region the function touches is off its stack. -/
theorem AP.offStk {r : BitVec 64 × Nat} (hr : r ∈ (A.sp, 576) :: A.reads) :
    r.1.toNat + r.2 ≤ (rspOf m0).toNat - (S + 4816) ∨ (rspOf m0).toNat + 8 ≤ r.1.toNat := by
  have h := P.off r hr
  have g := P.geo
  have e : (rspOf m0 - BitVec.ofNat 64 (S + 4816)).toNat = (rspOf m0).toNat - (S + 4816) :=
    KeccakGkr.toNat_sub_of_le g.1
  unfold Apart at h
  rw [addF, e] at h
  omega

/-- A byte of the function's stack. -/
theorem AP.stkByte {q : BitVec 64} (h1 : (rspOf m0).toNat - (S + 4816) ≤ q.toNat) (h2 : q.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? q).isSome ∧ Rd q ∧ Wr q := by
  have g := P.geo
  have hs : scratchRet m0 (S + addFrame) q := (KeccakGkr.scratchRet_iff (by rw [addF]; exact g.1) g.2.1).mpr (by rw [addF]; exact ⟨h1, h2⟩)
  refine ⟨?_, P.hSt q hs⟩
  obtain ⟨j, hj, rfl⟩ := Skip.eq_add_of_inRange hs
  exact P.stk.2.2 j hj

/-- A read region stays one of a walk's. -/
theorem AP.rreg (hs : Since (S + 4816) m0 d) {f r : BitVec 64 × Nat} (hr : r ∈ A.reads)
    (h1 : (rspOf m0).toNat - (S + 4816) ≤ f.1.toNat) (h2 : f.1.toNat + f.2 ≤ (rspOf m0).toNat + 8) : RReg Rd d f r := by
  obtain ⟨-, hn, hm⟩ := P.rs r hr
  have ho := P.offStk (List.mem_cons_of_mem _ hr)
  refine ⟨fun i hi ↦ hs.kept _ (hm i hi), hn, ?_, fun i hi ↦ P.hRd r (List.mem_cons_of_mem _ hr) _ (NativeRustcX64.Sym.Cfg.inRange_base_add hi)⟩
  unfold Apart; omega

/-- Words of a read region since the entry. -/
theorem AP.words (hs : Since (S + 4816) m0 d) {b : BitVec 64} {n : ℕ} {f : ℕ → ℕ} (hr : (b, 8 * n) ∈ A.reads)
    (h : WordsAt m0.dmem b n f) : WordsAt d.dmem b n f :=
  h.keep hs.same fun i hi ↦ by
    have ho := P.offStk (List.mem_cons_of_mem _ hr)
    have hn := h.1
    unfold NoWrap at hn
    rw [toNat_add_ofNat _ _ (by omega)]
    simp only at ho
    omega

/-- A word of a read region since the entry. -/
theorem AP.word (hs : Since (S + 4816) m0 d) {r : BitVec 64 × Nat} (hr : r ∈ A.reads) {o v : ℕ} (ho : o + 8 ≤ r.2)
    (h : WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) 8 v) : WordAt d.dmem (r.1 + BitVec.ofNat 64 o) 8 v :=
  h.of_agree fun i hi ↦ hs.same _ (by
    have hh := P.offStk (List.mem_cons_of_mem _ hr)
    have hn := (P.rs r hr).2.1
    unfold NoWrap at hn
    rw [addr_add, toNat_add_ofNat _ _ (by omega)]
    omega)

/-- The frame's region: mapped, not wrapping, within `Rd` and `Wr`. -/
theorem AP.frame (hs : Since (S + 4816) m0 d) : Mapped d.dmem (addBase m0) 4736 ∧ NoWrap (addBase m0) 4736 ∧
    ∀ i < 4736, Rd (addBase m0 + BitVec.ofNat 64 i) ∧ Wr (addBase m0 + BitVec.ofNat 64 i) := by
  have g := P.geo
  have e : ∀ i < 4736, (addBase m0 + BitVec.ofNat 64 i).toNat = (addBase m0).toNat + i := fun i hi ↦
    toNat_add_ofNat _ _ (by omega)
  refine ⟨fun i hi ↦ hs.kept _ (P.stkByte ?_ ?_).1, by unfold NoWrap; omega, fun i hi ↦ (P.stkByte ?_ ?_).2⟩ <;>
    · rw [e i hi]; omega

/-- **A step that writes only the frame, off its fixed bytes.** -/
theorem AP.step (h : Base (S + 4816) A F m0 d) (hk : Kept d.dmem d'.dmem)
    (hs : SameOutside d.dmem d'.dmem fun p ↦ ∃ o < 4736, p = addBase m0 + BitVec.ofNat 64 o ∧ ¬ Fix o)
    (hsp : rspOf d' = rspOf d) (hbp : reg d' .rbp = reg d .rbp) (hdf : d'.df = d.df) : Base (S + 4816) A F m0 d' := by
  have g := P.geo
  have e : ∀ i < 4736, (addBase m0 + BitVec.ofNat 64 i).toNat = (addBase m0).toNat + i := fun i hi ↦
    toNat_add_ofNat _ _ (by omega)
  have hw : ∀ {o v : Nat}, o + 8 ≤ 4736 → (∀ i < 8, Fix (o + i)) → WordAt d.dmem (addBase m0 + BitVec.ofNat 64 o) 8 v →
      WordAt d'.dmem (addBase m0 + BitVec.ofNat 64 o) 8 v := fun {o v} ho hx hw ↦ hw.of_agree fun i hi ↦ hs _ (by
    rintro ⟨o', ho', he, hn⟩
    rw [addr_add] at he
    have := congrArg BitVec.toNat he
    rw [e _ (by omega), e _ ho'] at this
    exact hn (by have h' := hx i hi; rwa [show o + i = o' by omega] at h'))
  refine ⟨⟨fun p hp ↦ (hs p ?_).trans (h.same p hp), fun p hp ↦ hk p (h.kept p hp), hsp.trans h.rsp, hbp.trans h.rbp,
    hdf.trans h.df, fun q hq ↦ (h.push q hq).of_agree fun i hi ↦ hs _ ?_⟩, fun p hp ↦ ?_, fun i hi ↦ ?_, fun q hq ↦ ?_,
    fun k hk q hq ↦ ?_⟩
  · rintro ⟨o, ho, rfl, -⟩
    rw [e o ho] at hp
    omega
  · rintro ⟨o, ho, he, -⟩
    have := congrArg BitVec.toNat he
    have hq2 : q.2 ≤ 40 := by
      simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [addr_add, e o ho, toNat_add_ofNat _ _ (by bv_omega)] at this
    have h48 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := by bv_omega
    omega
  · have h' := h.fw p hp
    simp only [fwords, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hb : 24 ≤ p.1 ∧ p.1 ≤ 104 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    exact hw (by omega) (fun i hi ↦ by unfold Fix; omega) h'
  · exact hw (by omega) (fun j hj ↦ by unfold Fix; omega) (h.srcs i hi)
  · exact hw (by unfold b2Off; omega) (fun j hj ↦ by unfold Fix b2Off; omega) (h.b2 q hq)
  · have hb : 4192 ≤ mdOff k ∧ mdOff k ≤ 4256 := by interval_cases k <;> decide
    exact hw (by omega) (fun j hj ↦ by unfold Fix; omega) (h.md k hk q hq)

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
