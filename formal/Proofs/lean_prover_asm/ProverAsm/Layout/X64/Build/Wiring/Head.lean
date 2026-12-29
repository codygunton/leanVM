module

public import ProverAsm.Layout.X64.Build.Wiring.Start
public import ProverAsm.Layout.X64.Build.Wiring.Walks
import ProverAsm.Heavy

/-!
# The bus's wiring in `cpu::prove_execution`: the one list (4234 to 4352)

`head_run`: from the three lists of `(source, adj)` that the loop over the tables made, the code makes one list of 167
entries, and frees the three. It ends at 4352, or at the stop of a failed allocation.

`ListsAt` is the premise at 4234. Writer: the loop over the tables (3748 to 4234).
-/

namespace ProverAsm.Layout.X64.Wiring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Runtime.Fragment (fragBase)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- **The three lists at 4234**: the push list `A`, the pull list `B` and the count list `C`, each its address and its
capacity, in live blocks; their entries; the frame's words with their headers and the sides' counts; the limit of an
allocation at `920(%rsp)`; the lengths in RBP and R14. -/
structure ListsAt (σ0 : RtState) (m0 : MachineData) (bA bB bC : BitVec 64 × Nat) (a b c : List UInt8) : Prop where
  rbp : reg m0 .rbp = BitVec.ofNat 64 nPush
  r14 : reg m0 .r14 = BitVec.ofNat 64 nPull
  capA : WordAt m0.dmem (frameAt m0 1264) 8 bA.2
  ptrA : WordAt m0.dmem (frameAt m0 1272) 8 bA.1.toNat
  capB : WordAt m0.dmem (frameAt m0 1712) 8 bB.2
  ptrB : WordAt m0.dmem (frameAt m0 1720) 8 bB.1.toNat
  capC : WordAt m0.dmem (frameAt m0 320) 8 bC.2
  ptrC : WordAt m0.dmem (frameAt m0 328) 8 bC.1.toNat
  lenC : WordAt m0.dmem (frameAt m0 336) 8 nCount
  limit : WordAt m0.dmem (frameAt m0 920) 8 9223372036854775800
  cntA : WordAt m0.dmem (frameAt m0 72) 8 nPush
  cntB : WordAt m0.dmem (frameAt m0 88) 8 nPull
  cntC : WordAt m0.dmem (frameAt m0 136) 8 nCount
  liveA : (bA.1, 16 * bA.2) ∈ σ0.live
  liveB : (bB.1, 16 * bB.2) ∈ σ0.live
  liveC : (bC.1, 16 * bC.2) ∈ σ0.live
  neAB : (bA.1, 16 * bA.2) ≠ (bB.1, 16 * bB.2)
  neAC : (bA.1, 16 * bA.2) ≠ (bC.1, 16 * bC.2)
  neBC : (bB.1, 16 * bB.2) ≠ (bC.1, 16 * bC.2)
  lenA : nPush ≤ bA.2
  lenB : nPull ≤ bB.2
  lenC' : nCount ≤ bC.2
  entA : Entries a srcPush
  entB : Entries b srcPull
  entC : Entries c srcCount
  txtA : BytesAt m0.dmem bA.1 a
  txtB : BytesAt m0.dmem bB.1 b
  txtC : BytesAt m0.dmem bC.1 c

/-! ## Values of conditions -/

/-- A test of a value for zero. -/
theorem test_eval [Kraken.Labels] (env : Env) (j : Nat) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = decide (env.vars j = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.vars j) (env.vars j)) (BitVec.ofNat 64 0) = _
  rw [eq64, and64, BitVec.and_self]
  rfl

theorem zero_eval [Kraken.Labels] (env : Env) (j : Nat) :
    (SBool.cmp .eq .W64 (.var j) (.lit 0)).eval env = decide (env.vars j = 0) := by
  show CmpOp.apply .eq .W64 (env.vars j) (BitVec.ofNat 64 0) = _
  rw [eq64]
  rfl

/-- The byte that `sete` and `seta` wrote is zero: the size is no overflow. -/
theorem fits_eval [Kraken.Labels] (env : Env) : (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg .rcx) (.lit 0))
    (.lit 1152921504606846720)) (.lit 0)).eval env = true := by
  have hlow : ∀ (y : BitVec 64) (z : BitVec 8), low .W8 (y.replaceLow z) = z := fun y z => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi8 : i < 8 := hi
    simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
    change (decide (i < 8) && (decide (i < 64) && ((y.drop 8) ++ z).getLsbD i)) = _
    rw [BitVec.getLsbD_append]
    simp [hi8, show i < 64 by omega]
  show (low .W8 (ext .W8 (low .W8 ((env.regs .rcx).replaceLow (low .W8 (BitVec.ofNat 64 0))) |||
    low .W8 (BitVec.ofNat 64 1152921504606846720))) == low .W8 (BitVec.ofNat 64 0)) = true
  rw [hlow]
  decide +kernel

/-! ## Stops -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 : MachineData}
  {old new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} {A : Cut2} {rs : List (Nat × Nat)}
  {g : Nat → BitVec 64} {st st' : MachineState} {Sy S1 : SState}

theorem stopC_shape (i : Nat) : Shape (stopC i) [] := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The stop of a failed allocation**: the call of `handle_error` with an alignment that is not 0. -/
theorem stop_run (hp : Placed code k) (h0 : StartOk rt S σ0 m0) (hS : 8 ≤ S) (hA : Atc k m0 A g st)
    (hs : Shape A rs) (hm : Match (A.envAt k g st.data) Sy st'.data) {i : Nat}
    (hpc : st'.pc = Host.addrOf (k + i)) (hR : Run rt S σ0 m0 old new txt σ st'.data)
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 [] A (stopC i) 8 Sy lim = true)
    (hw : run code jt cuts i (stopC i).S = some [⟨[], S1, .call rawVecHandleErrorLabel (i + 1)⟩])
    (hdi : S1.reg .rdi = some (.lit 8)) : Eventually (step1 Host.exe) AllocStop st' := by
  have hB := hA.jump0 h0 hS hs (stopC_shape i) hm hpc hR hok rfl rfl
  refine hB.walk hp hw ⟨rfl, trivial⟩ ⟨fun st2 ⟨hm2, _, hpc2⟩ => .done _ (.inr ⟨hpc2.1, ?_⟩), trivial⟩
  rw [show reg st2.data .rdi = _ from hm2.regs _ _ hdi]
  show BitVec.ofNat 64 8 ≠ 0
  decide

/-! ## The start -/

/-- The frame's word at `o(%rsp)`, for a cut. -/
theorem fw_bytes (h0 : StartOk rt S σ0 m0) (hS : 8 ≤ S) (hl : Low m0 g) (hs : Shape A rs) {d : MachineData} {o v : Nat}
    {s : Sym} (h : WordAt d.dmem (frameAt m0 o) 8 v) (hv : v < 2 ^ 64)
    (he : s.eval (A.envAt k g d) = BitVec.ofNat 64 v) : ∀ i < (fw o s).n, d.dmem.get?
      ((A.envAt k g d).base (fw o s).r + BitVec.ofNat 64 ((fw o s).off + i)) =
        some (byteOf ((fw o s).v.eval (A.envAt k g d)) i) := fun i hi => by
  have h1 := h0.low
  have hb : (A.envAt k g d).base 0 = fragBase m0 := Env.base_eq (n := 2896) (region_get hs hl (by decide))
  show d.dmem.get? ((A.envAt k g d).base 0 + BitVec.ofNat 64 (o + 8 + i)) = some (byteOf (s.eval _) i)
  rw [hb, he, ← word_bytes (a := rspOf m0) h hv i hi]
  congr 1
  show rspOf m0 - BitVec.ofNat 64 8 + _ = _
  rw [show o + 8 + i = 8 + (o + i) by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- The ghosts at the start. -/
def g4234 [Kraken.Labels] (m0 : MachineData) (bA bB bC : BitVec 64 × Nat) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m0 8 j else if j < 25 then addrOf (labAt (j - 17)).1 else match j with
  | 30 => BitVec.ofNat 64 bA.2
  | 31 => bA.1
  | 32 => BitVec.ofNat 64 bB.2
  | 33 => bB.1
  | 34 => BitVec.ofNat 64 bC.2
  | 35 => bC.1
  | _ => 0

omit [Host] in
theorem low_of [Kraken.Labels] {g : Nat → BitVec 64} (h1 : ∀ j < 18, g j = fixedG m0 8 j)
    (h2 : ∀ r < 8, 1 ≤ r → g (17 + r) = addrOf (labAt r).1) : Low m0 g := by
  refine ⟨⟨fun r => ?_, ?_, ?_⟩, h2⟩
  · rw [h1 _ (by cases r <;> decide), fixedG_reg]
  · rw [h1 16 (by decide)]
    rfl
  · rw [h1 17 (by decide)]
    exact BitVec.sub_add_cancel _ _

omit [Host] in
theorem low_g4234 [Kraken.Labels] {bA bB bC : BitVec 64 × Nat} : Low m0 (g4234 m0 bA bB bC) :=
  low_of (fun j hj => by unfold g4234; rw [ite_eq_left hj]) fun r h8 h1 => by
    unfold g4234
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

variable {bA bB bC : BitVec 64 × Nat} {a b c : List UInt8}

omit [Host] in
/-- Facts on a live block at the start. -/
theorem live_cap [Kraken.Labels] (h0 : StartOk rt S σ0 m0) {p : BitVec 64} {n : Nat} (h : (p, 16 * n) ∈ σ0.live) :
    16 * n < 2 ^ 63 ∧ p.toNat + 16 * n < 2 ^ 64 := by
  obtain ⟨-, -, -, h1, -, h2⟩ := h0.rt.2.1.2.2 _ h
  exact ⟨h1, h2⟩

omit [Host] in
theorem ofNat_self (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by simp

theorem k0_at (h0 : StartOk rt S σ0 m0) (hrod : RodOk m0) (hS : 8 ≤ S) (hL : ListsAt σ0 m0 bA bB bC a b c) :
    Atc k m0 k0 (g4234 m0 bA bB bC) ⟨m0, Host.addrOf (k + 4234)⟩ := by
  have hs : Shape k0 [] := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hl := low_g4234 (m0 := m0) (bA := bA) (bB := bB) (bC := bC)
  have cA := live_cap h0 hL.liveA
  have cB := live_cap h0 hL.liveB
  have cC := live_cap h0 hL.liveC
  refine atc_build (B := k0) h0 hrod hS (Run.start h0) hs (by decide +kernel) hl
    (fun _ h => absurd h List.not_mem_nil) (fun _ _ _ _ _ h => (by cases h)) (fun p hp => ?_) (fun w hw => ?_)
    fun _ h => absurd h List.not_mem_nil
  · simp only [k0, cut, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · have hb : (k0.envAt k (g4234 m0 bA bB bC) m0).base 0 = fragBase m0 :=
        Env.base_eq (n := 2896) (region_get hs hl (by decide))
      show rspOf m0 = (k0.envAt k (g4234 m0 bA bB bC) m0).base 0 + BitVec.ofInt 64 8
      rw [hb]
      exact (BitVec.sub_add_cancel _ _).symm
    · exact hL.rbp
    · exact hL.r14
  · rcases List.mem_append.mp hw with hw | hw
    · refine .inr ?_
      simp only [cntW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fw_bytes h0 hS hl hs hL.capA (by omega) rfl
      · exact fw_bytes h0 hS hl hs hL.ptrA (BitVec.isLt _) (ofNat_self _)
      · exact fw_bytes h0 hS hl hs hL.capB (by omega) rfl
      · exact fw_bytes h0 hS hl hs hL.ptrB (BitVec.isLt _) (ofNat_self _)
      · exact fw_bytes h0 hS hl hs hL.capC (by omega) rfl
      · exact fw_bytes h0 hS hl hs hL.ptrC (BitVec.isLt _) (ofNat_self _)
      · exact fw_bytes h0 hS hl hs hL.lenC (by decide) rfl
      · exact fw_bytes h0 hS hl hs hL.limit (by decide) rfl
      · exact fw_bytes h0 hS hl hs hL.cntA (by decide) rfl
      · exact fw_bytes h0 hS hl hs hL.cntB (by decide) rfl
      · exact fw_bytes h0 hS hl hs hL.cntC (by decide) rfl
    · exact .inl hw

/-! ## The runs -/

/-- **A live block of the start that is not taken back** is as at the start. -/
theorem Run.old_same (h0 : StartOk rt S σ0 m0) {d : MachineData} (h : Run rt S σ0 m0 old new txt σ d)
    {x : BitVec 64 × Nat} (hx : x ∈ σ0.live) (hn : x ∉ old) {q : BitVec 64} (hq : InRange x.1 x.2 q) :
    d.dmem.get? q = m0.dmem.get? q ∧ ¬HeapBase σ0 m0 old q := by
  obtain ⟨i, hi, rfl⟩ := exists_off hq
  have hb : ¬HeapBase σ0 m0 old (x.1 + BitVec.ofNat 64 i) := by
    rintro (h1 | h1 | ⟨y, hy, h1⟩)
    · exact h0.rt.2.1.1 x hx i hi h1
    · exact not_none_of_some ((h0.rt.2.1.2.2 x hx).1 i hi) h1
    · exact live_not_both h0.rt.2.1 hx (h.taken y hy) (fun he => hn (he ▸ hy)) hq h1
  exact ⟨h.heap.mem hb fun hs => (h0.stk _ hs.1).1.2.2 x hx hq, hb⟩

theorem Run.retxt (h0 : StartOk rt S σ0 m0) {d : MachineData} (h : Run rt S σ0 m0 old new txt σ d)
    {txt' : List (BitVec 64 × List UInt8)} (ht : ∀ t ∈ txt', (∃ b ∈ new, TxtIn t b) ∧ BytesAt d.dmem t.1 t.2) :
    Run rt S σ0 m0 old new txt' σ d :=
  h.write h0 (W := fun _ => False) (fun _ _ => rfl) (fun _ hq => hq) rfl (fun _ hq => hq.elim) fun t hts => .inr (ht t hts)

/-- One of the three `memcpy`s. -/
theorem copy_old {B : Cut2} (hc : CallAt k m0 A B g st st' Sy "memcpy" []) (h0 : StartOk rt S σ0 m0) (hS : Sr + 8 ≤ S)
    (hspec : MemcpySpec Sr) {txt' : List (BitVec 64 × List UInt8)} {p L : BitVec 64} {cap o n : Nat} {bs : List UInt8}
    (hR : Run rt S σ0 m0 [] [(L, 16 * nAll)] txt σ st.data) (hlv : (p, 16 * cap) ∈ σ0.live) (hn : bs.length = 16 * n)
    (hn0 : 0 < n) (hcap : n ≤ cap) (hbs : BytesAt m0.dmem p bs) {s1 s2 : Sym}
    (hdi : Sy.reg .rdi = some s1) (hs1 : s1.eval (A.envAt k g st.data) = L + BitVec.ofNat 64 o)
    (hsi : Sy.reg .rsi = some s2) (hs2 : s2.eval (A.envAt k g st.data) = p)
    (hdx : Sy.reg .rdx = some (.lit (16 * n))) (ho : o + 16 * n ≤ 16 * nAll)
    (ht : ∀ t ∈ txt', t = (L + BitVec.ofNat 64 o, bs) ∨ t ∈ txt ∧ ∃ o' , t.1 = L + BitVec.ofNat 64 o' ∧
      o' + t.2.length ≤ o) :
    Eventually (step1 Host.exe) (fun st2 => Atc k m0 B g st2 ∧
      Run rt S σ0 m0 [] [(L, 16 * nAll)] txt' σ st2.data) st' := by
  have hc2 := live_cap h0 hlv
  have hsub : ∀ {q}, InRange p (16 * n) q → InRange p (16 * cap) q := fun hq => by
    obtain ⟨i, hi, rfl⟩ := exists_off (b := (p, 16 * n)) hq
    exact inRange_lt (by dsimp only at hi; omega)
  have hL := (hR.heap.rtAt.2.1.2.2 _ (hR.heap.mem_live List.mem_cons_self)).2.2.2.2.2
  dsimp only at hL
  refine memcpy_call hc h0 hS hspec hR hdi hs1 hsi hs2 hdx hn (by omega) List.mem_cons_self (by dsimp only; omega)
    (by unfold NoWrap; omega) (fun q hq hq' => ?_) (fun σ' d' h' i hi => ?_) fun t htt => ?_
  · exact (hR.old_same h0 hlv List.not_mem_nil (hsub hq)).2 (hR.heap.base _ List.mem_cons_self q hq')
  · rw [(h'.old_same h0 hlv List.not_mem_nil (hsub (inRange_lt (by omega)))).1]
    exact hbs i hi
  · refine (ht t htt).imp id fun ⟨h1, o', h2, h3⟩ => ⟨h1, fun i hi hq => ?_⟩
    have e1 : (L + BitVec.ofNat 64 o).toNat = L.toNat + o := toNat_add_ofNat _ _ (by omega)
    rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1, h2, BitVec.add_assoc, ← BitVec.ofNat_add,
      toNat_add_ofNat _ _ (by omega)] at hq
    omega

end

end

end ProverAsm.Layout.X64.Wiring
