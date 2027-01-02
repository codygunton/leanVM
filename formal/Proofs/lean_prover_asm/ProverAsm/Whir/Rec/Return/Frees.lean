module

public import ProverAsm.Whir.Rec.Return.Leave
import all ProverAsm.Whir.Rec.Return.Walks
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The return: the chain of the frees (x86-64)

- `free_one`: one buffer of `freesR`.
- `free_opened`: the buffers of a commitment whose tag is in the frame: none for the tag of all ones, no codeword's for the tag 2. The code has it twice: for a later commitment (8215) and for the stack's (8243).
- `free_fresh`: the equality table and the new commitment, where a level that is not the last finds no nonce (7890).
- `frees_return`: from block `_1381` (directive 8215) to the return.
-/

namespace ProverAsm.Whir.Rec.Return

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Model.Transcript (ProverState)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The frees of a commitment: the directive that reads the tag, the tag's word; the frees of the two NTT tables; the directive that looks at the tag again; the frees of the codeword and the tree. -/
structure ComFrees where
  i : Nat
  o : Nat
  f1 : Nat × Nat × Nat × Nat
  f2 : Nat × Nat × Nat × Nat
  f3 : Nat × Nat × Nat × Nat
  f4 : Nat × Nat × Nat × Nat

/-- A later commitment's. -/
def comL : ComFrees := ⟨8215, 1680, (8219, 1752, 1760, 8223), (8223, 1776, 1784, 8228), (8233, 1728, 1736, 8238), (8238, 1800, 1808, 8243)⟩
/-- The stack's. -/
def comZ : ComFrees := ⟨8243, 72, (8247, 912, 816, 8251), (8251, 896, 824, 8256), (8261, 592, 808, 8266), (8266, 904, 208, 8271)⟩

/-- **The names of a commitment's buffers**, in the order of the frees, for its tag `t`. -/
def ComNames (c : ComFrees) (m0 : MachineData) (t : Nat) (ns : List (BitVec 64)) (m : MachineData) : Prop :=
  (t < 3 ∧ ns = frBuf m0 c.f1.2.1 c.f1.2.2.1 m ++ (frBuf m0 c.f2.2.1 c.f2.2.2.1 m ++ ((if t = 2 then [] else frBuf m0 c.f3.2.1 c.f3.2.2.1 m) ++ frBuf m0 c.f4.2.1 c.f4.2.2.1 m))) ∨ t = 2 ^ 64 - 1 ∧ ns = []

/-- The walks of a commitment's two looks at its tag. -/
def comOk (c : ComFrees) : Bool :=
  (match run recCode jtR cutsR (atT c.i c.o).i (atT c.i c.o).S with
    | some [⟨c0, S0, t0⟩, ⟨c1, S1, t1⟩] => decide (c0 = [(.cmp .eq .W64 (.var 19) (.lit 18446744073709551615), true)] ∧ c1 = [(.cmp .eq .W64 (.var 19) (.lit 18446744073709551615), false)] ∧
        t0 = .at c.f4.2.2.2 ∧ t1 = .at c.f1.1) &&
        [S0, S1].all fun S ↦ writesWithin S [] && S.reg .rsp == some (.ptr 0 (8 : Nat)) && S.reg .rbp == some (.reg .rbp) && S.reg .rbx == some (.var 19)
    | _ => false) &&
  match run recCode jtR cutsR (atK c.f2.2.2.2).i (atK c.f2.2.2.2).S with
    | some [⟨c0, S0, t0⟩, ⟨c1, S1, t1⟩, ⟨c2, S2, t2⟩] => decide (c0 = [(.cmp .eq .W64 (.bin .and .W64 (.var 19) (.var 19)) (.lit 0), true)] ∧
        c1 = [(.not (.cmp .eq .W64 (.var 19) (.lit 1)), true), (.cmp .eq .W64 (.bin .and .W64 (.var 19) (.var 19)) (.lit 0), false)] ∧
        c2 = [(.not (.cmp .eq .W64 (.var 19) (.lit 1)), false), (.cmp .eq .W64 (.bin .and .W64 (.var 19) (.var 19)) (.lit 0), false)] ∧
        t0 = .at c.f3.1 ∧ t1 = .at c.f4.1 ∧ t2 = .at c.f3.1) &&
        [S0, S1, S2].all fun S ↦ writesWithin S [] && S.reg .rsp == some (.ptr 0 (8 : Nat)) && S.reg .rbp == some (.reg .rbp)
    | _ => false

end

theorem coms_ok : (comOk comL && comOk comZ) = true := by decide +kernel

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {p : BitVec 64} {m0 sb : MachineData}
  {lines : Nat → BitVec 64 × Nat} {K B D : List (BitVec 64 × Nat)} {k : Nat} {st s0 : MachineState} {R : MachineState → Prop}
  (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks p m0) (hAr : Args σ T pool wp tb cell sc blocks p m0 8) (hSr : Sr + (recFrame + 8) ≤ S)
include hp hfree H hAr hSr

/-- A state on the way, `K` the blocks that stay, `own` those that are held. -/
local notation "Way" => fun (σ' : RtState) (own : List (BitVec 64 × Nat)) (m : MachineData) ↦ Mid rt S σ T pool wp tb cell sc blocks p m0 (MachineData.dmem sb) K recFrame σ' lines own [] m

/-- **One free**, if there is a buffer: `B` is its block, or nothing. -/
theorem free_one {x : Nat × Nat × Nat × Nat} (hx : x ∈ freesR) (hM : Way σ' (B ++ D) st.data) (hsub : ∀ b ∈ K, b ∈ D) (hB : B.map (·.1) = frBuf m0 x.2.1 x.2.2.1 sb) (hpc : st.pc = Host.addrOf (k + x.1)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', Way σ'' D st'.data → st'.pc = Host.addrOf (k + x.2.2.2) → (∀ r ∈ [Reg64.rbx, .rbp], reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨h1, h2⟩ := (show ∀ x ∈ freesR, x.2.1 + 8 ≤ recFrame ∧ x.2.2.1 + 8 ≤ recFrame by decide) x hx
  have e : recFrame = 7816 := rfl
  exact free_opt_of hp hfree H hAr hSr (List.all_eq_true.mp freesR_ok x hx) ⟨h1, h2⟩ hM hsub (hB.trans (frBuf_same hM.frame rfl rfl (by show _ ≤ recFrame + 8 + 8; omega) (by show _ ≤ recFrame + 8 + 8; omega)).symm) hpc hr fun st' σ'' h1 h2 h3 h4 ↦
    cont st' σ'' h1 h2 (fun r hr ↦ h3 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) h4

omit hfree hAr hSr hp in
theorem none_extra (m : MachineData) : Extra S m0 m [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩

/-- **The buffers of a commitment.** RBP stays. -/
theorem free_com {c : ComFrees} (hc : c = comL ∨ c = comZ) {t : Nat} (ht : FrWord m0 c.o t sb) (hM : Way σ' (B ++ D) st.data) (hsub : ∀ b ∈ K, b ∈ D) (hB : ComNames c m0 t (B.map (·.1)) sb) (hpc : st.pc = Host.addrOf (k + c.i)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', Way σ'' D st'.data → st'.pc = Host.addrOf (k + c.f4.2.2.2) → reg st'.data .rbp = reg st.data .rbp → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hS : recFrame + 8 ≤ S := by omega
  have hok : comOk c = true := by
    have := coms_ok
    rw [Bool.and_eq_true] at this
    rcases hc with rfl | rfl
    exacts [this.1, this.2]
  have hf : (c.f1 ∈ freesR ∧ c.f2 ∈ freesR ∧ c.f3 ∈ freesR ∧ c.f4 ∈ freesR) ∧ c.f1.2.2.2 = c.f2.1 ∧ c.f3.2.2.2 = c.f4.1 ∧ c.o + 8 ≤ 7832 := by
    rcases hc with rfl | rfl <;> exact ⟨⟨by decide, by decide, by decide, by decide⟩, rfl, rfl, by decide⟩
  have ht64 : t < 2 ^ 64 := ht.2 ▸ wordOf_lt _ _
  obtain ⟨⟨g1, g2, g3, g4⟩, j1, j3, ho⟩ := hf
  unfold comOk at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hT, hK⟩ := hok
  split at hT
  swap
  · cases hT
  rename_i c0 S0 t0 c1 S1 t1 he
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hT
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, hT⟩ := hT
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, -⟩ := hT S0 (by simp)
  obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := hT S1 (by simp)
  let gT := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, BitVec.ofNat 64 t]
  have hAT : WideAt m0 recFrame [] (atT c.i c.o) gT := rfl
  refine seg_walk H hS hp hM.kept he hAT (none_extra H _) hpc (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr ⟨fun t4 hl hr4 ↦ ?_, fun t4 hl hr4 ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inl ⟨rfl, Nat.le_add_left _ _, word_nat (hM.word ht rfl ho)⟩⟩
  · -- No commitment.
    obtain ⟨M4, -, rg, -⟩ := seg_leaf H hAr hS hM.kept hAT (none_extra H _) hM.sub hl (f' := recFrame) (o := 8) a2 (by omega) a1 fun p hp' ↦ absurd hp' List.not_mem_nil
    have M4 := hM.trans_keep M4
    have e := ofNat_inj64 ht64 (by decide) ((is_eq hl.2.1.1).mpr rfl)
    rcases hB with ⟨h3, -⟩ | ⟨-, h3⟩
    · omega
    · obtain rfl := List.map_eq_nil_iff.mp h3
      exact cont t4 σ' M4 hl.2.2 (rg .rbp a3) hr4
  obtain ⟨M4, -, rg, -⟩ := seg_leaf H hAr hS hM.kept hAT (none_extra H _) hM.sub hl (f' := recFrame) (o := 8) b2 (by omega) b1 fun p hp' ↦ absurd hp' List.not_mem_nil
  have M4 := hM.trans_keep M4
  have rbx : reg t4.data .rbx = BitVec.ofNat 64 t := rg .rbx b4
  obtain ⟨h3, hB⟩ : t < 3 ∧ _ := hB.resolve_right fun h ↦ by
    have h2 : BitVec.ofNat 64 t = BitVec.ofNat 64 (2 ^ 64 - 1) → false = true := (is_eq hl.2.1.1).mp
    exact absurd (h2 (by rw [h.1])) (by decide)
  obtain ⟨B1, B', rfl, e1, hB⟩ := List.map_eq_append_iff.mp hB
  obtain ⟨B2, B', rfl, e2, hB⟩ := List.map_eq_append_iff.mp hB
  obtain ⟨B3, B4, rfl, e3, e4⟩ := List.map_eq_append_iff.mp hB
  have M4 : Way σ' (B1 ++ (B2 ++ (B3 ++ (B4 ++ D)))) t4.data := by simpa only [List.append_assoc, frOf, List.filter_nil, List.map_nil, List.append_nil] using M4
  refine free_one hp hfree H hAr hSr g1 M4 (fun b hb ↦ by simp [hsub b hb]) e1 hl.2.2 hr4 fun t5 σ5 M5 p5 q5 r5 ↦ ?_
  refine free_one hp hfree H hAr hSr g2 M5 (fun b hb ↦ by simp [hsub b hb]) e2 (by rw [p5, j1]) r5 fun t6 σ6 M6 p6 q6 r6 ↦ ?_
  have bp6 : reg t6.data .rbp = reg st.data .rbp := (q6 _ (by simp)).trans ((q5 _ (by simp)).trans (rg .rbp b3))
  split at hK
  swap
  · cases hK
  rename_i d0 U0 u0 d1 U1 u1 d2 U2 u2 hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hK
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hK⟩ := hK
  let gK := gv t6.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, BitVec.ofNat 64 t]
  have hAK : WideAt m0 recFrame [] (atK c.f2.2.2.2) gK := rfl
  -- The codeword's buffer and the tree's.
  have tree : ∀ {u : MachineState} {σ1 : RtState}, Way σ1 (B4 ++ D) u.data → u.pc = Host.addrOf (k + c.f4.1) → reg u.data .rbp = reg st.data .rbp → Reaches s0 u → Eventually (step1 Host.exe) R u := fun M8 p8 q8 r8 ↦
    free_one hp hfree H hAr hSr g4 M8 hsub e4 p8 r8 fun t9 σ9 M9 p9 q9 r9 ↦ cont t9 σ9 M9 p9 ((q9 _ (by simp)).trans q8) r9
  have word : t ≠ 2 → ∀ {u : MachineState}, Way σ6 (B3 ++ (B4 ++ D)) u.data → u.pc = Host.addrOf (k + c.f3.1) → reg u.data .rbp = reg st.data .rbp → Reaches s0 u → Eventually (step1 Host.exe) R u := fun h2 {u} M7 p7 q7 r7 ↦ by
    rw [ite_eq_right h2] at e3
    exact free_one hp hfree H hAr hSr g3 M7 (fun b hb ↦ by simp [hsub b hb]) e3 p7 r7 fun t8 σ8 M8 p8 q8 r8 ↦ tree M8 (by rw [p8, j3]) ((q8 _ (by simp)).trans q7) r8
  have hz : ∀ {b : Bool}, CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 t)) (BitVec.ofNat 64 0) = b → (t = 0 ↔ b = true) := fun {b} h ↦ by
    rw [and_same] at h
    exact ⟨fun h0 ↦ (is_eq h).mp (by rw [h0]), fun h0 ↦ ofNat_inj64 ht64 (by decide) ((is_eq h).mpr h0)⟩
  have hone : ∀ {b : Bool}, (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 1)) = b → (t = 1 ↔ b = false) := fun {b} h ↦
    ⟨fun h0 ↦ (not_eq h).mp (by rw [h0]), fun h0 ↦ ofNat_inj64 ht64 (by decide) ((not_eq h).mpr h0)⟩
  have leaf : ∀ {lf : Leaf} {u : MachineState}, lf.Holds ((atK c.f2.2.2.2).envAt k gK t6.data) k u → (writesWithin lf.S [] = true ∧ lf.S.reg .rsp = some (.ptr 0 (8 : Nat))) ∧ lf.S.reg .rbp = some (.reg .rbp) →
      Way σ6 (B3 ++ (B4 ++ D)) u.data ∧ reg u.data .rbp = reg st.data .rbp := fun {lf u} hl7 ⟨⟨c1, c2⟩, c3⟩ ↦ by
    obtain ⟨M7, -, rg, -⟩ := seg_leaf H hAr hS M6.kept hAK (none_extra H _) M6.sub hl7 (f' := recFrame) (o := 8) c2 (by omega) c1 fun p hp' ↦ absurd hp' List.not_mem_nil
    exact ⟨by simpa [frOf] using M6.trans_keep M7, (rg .rbp c3).trans bp6⟩
  refine seg_walk H hS hp M6.kept hk hAK (none_extra H _) p6 (fun p hp' ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ r6 ⟨fun t7 hl7 hr7 ↦ ?_, fun t7 hl7 hr7 ↦ ?_, fun t7 hl7 hr7 ↦ ?_, trivial⟩
  · simp only [atK, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr (((q6 _ (by simp)).trans (q5 _ (by simp))).trans rbx))
  · obtain ⟨M7, q7⟩ := leaf hl7 (hK U0 (by simp))
    have := (hz hl7.2.1.1).mpr rfl
    exact word (by omega) M7 hl7.2.2 q7 hr7
  · obtain ⟨M7, q7⟩ := leaf hl7 (hK U1 (by simp))
    have h0 := mt (hz hl7.2.1.2.1).mp (by decide)
    have h1 := mt (hone hl7.2.1.1).mp (by decide)
    rw [ite_eq_left (by omega : t = 2)] at e3
    obtain rfl := List.map_eq_nil_iff.mp e3
    exact tree M7 hl7.2.2 q7 hr7
  · obtain ⟨M7, q7⟩ := leaf hl7 (hK U2 (by simp))
    have := (hone hl7.2.1.1).mpr rfl
    exact word (by omega) M7 hl7.2.2 q7 hr7

end

#guard_axioms free_one
#guard_axioms free_com

end

/-! ## From block `_1381` to the return -/

public section

theorem bpl_zero {x : BitVec 64} {b : Bool} (h : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x x) (BitVec.ofNat 64 0) = b) : x.toNat % 256 = 0 ↔ b = true := by
  have e : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x x) (BitVec.ofNat 64 0) = (x.setWidth 8 == 0#8) := by
    show (BitVec.setWidth 8 (BitVec.setWidth 64 (x.setWidth 8 &&& x.setWidth 8)) == BitVec.setWidth 8 (BitVec.ofNat 64 0)) = _
    rw [BitVec.and_self, show BitVec.setWidth 8 (BitVec.setWidth 64 (x.setWidth 8)) = x.setWidth 8 from by ext i hi; simp]
    rfl
  rw [← h, e, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth]
  rfl

theorem wP_ok : writesWithin wP.S0 [] = true ∧ wP.S0.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ wP.S0.reg .rbp = some (.reg .rbp) := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {m0 : MachineData}
  {lines : Nat → BitVec 64 × Nat} {K Bo Bz Bm Bw Br : List (BitVec 64 × Nat)} {k : Nat} {st : MachineState} {t1 t2 al : Nat} {ps : ProverState}

/-- **From block `_1381` to the return**: the buffers of the opened commitment `Bo`, of the stack's `Bz`, of the stack's own `Vec` `Bm`, of the weight and the polynomial `Bw`, if BPL is not 0, and of the challenges `Br` are freed; the
transcript's blocks `K` stay. -/
theorem frees_return (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 8)
    (hSr : Sr + (recFrame + 8) ≤ S) (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines (Bo ++ (Bz ++ (Bm ++ (Bw ++ (Br ++ K))))) st.data) (ht : TranscriptAt K a.ps ps st.data)
    (w1 : FrWord m0 1680 t1 st.data) (w2 : FrWord m0 72 t2 st.data) (h1 : ComNames comL m0 t1 (Bo.map (·.1)) st.data) (h2 : ComNames comZ m0 t2 (Bz.map (·.1)) st.data) (h3 : Bm.map (·.1) = frBuf m0 448 664 st.data)
    (h4 : al ≠ 0 ∧ Bw.map (·.1) = frBuf m0 184 464 st.data ++ frBuf m0 496 504 st.data ∨ al = 0 ∧ Bw = []) (h5 : Br.map (·.1) = frBuf m0 688 696 st.data) (hbp : (reg st.data .rbp).toNat % 256 = al)
    (hpc : st.pc = Host.addrOf (k + 8215)) : Eventually (step1 Host.exe) (RecReturned rt S σ T pool wp tb cell sc a m0 ps al) st := by
  have hS : recFrame + 8 ≤ S := by omega
  have hnd := own_nodup hk.own hk.la
  have hKn : K.Nodup := hnd.sublist (((((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _))
  have M0 : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem K recFrame σ' lines (Bo ++ (Bz ++ (Bm ++ (Bw ++ (Br ++ K))))) [] st.data := (Mid.start hk).less fun b hb ↦ by simp [hb]
  refine free_com hp hfree H hAr hSr (.inl rfl) w1 M0 (fun b hb ↦ by simp [hb]) h1 hpc (.refl st) fun s1 σ1 M1 p1 b1 r1 ↦ ?_
  refine free_com hp hfree H hAr hSr (.inr rfl) w2 M1 (fun b hb ↦ by simp [hb]) h2 p1 r1 fun s2 σ2 M2 p2 b2 r2 ↦ ?_
  refine free_one hp hfree H hAr hSr (x := (8271, 448, 664, 8276)) (by decide) M2 (fun b hb ↦ by simp [hb]) h3 p2 r2 fun s3 σ3 M3 p3 b3 r3 ↦ ?_
  have b3 : reg s3.data .rbp = reg st.data .rbp := (b3 _ (by simp)).trans (b2.trans b1)
  -- The last buffer, and the return.
  have last : ∀ {u : MachineState} {σu : RtState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem K recFrame σu lines (Br ++ K) [] u.data → u.pc = Host.addrOf (k + 8288) →
      reg u.data .rbp = reg st.data .rbp → Reaches st u → Eventually (step1 Host.exe) (RecReturned rt S σ T pool wp tb cell sc a m0 ps al) u := fun M p b r ↦ by
    refine free_one hp hfree H hAr hSr (x := (8288, 688, 696, 8293)) (by decide) M (fun b hb ↦ hb) h5 p r fun s7 σ7 M7 p7 b7 _ ↦ ?_
    obtain ⟨sp, bufs, t1, t2, t3⟩ := ht
    refine leave hp H hS M7.kept (fun _ h ↦ h) hKn ⟨sp, bufs, t1, ?_, t3⟩ (by rw [b7 _ (by simp), b]; exact hbp) p7
    exact Eqs.proverState (Eqs.ofOwn M7.held (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) M7.same t3 t2
  let g := gv s3.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hA : WideAt m0 recFrame [] (atN 8276) g := rfl
  obtain ⟨a1, a2, a3⟩ := wP_ok
  refine seg_walk H hS hp M3.kept wP hA (none_extra H _) p3 (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ r3 ⟨fun s4 hl r4 ↦ ?_, fun s4 hl r4 ↦ ?_, trivial⟩
  · obtain ⟨M4, -, rg, -⟩ := seg_leaf H hAr hS M3.kept hA (none_extra H _) M3.sub hl (f' := recFrame) (o := 8) a2 (by omega) a1 fun p hp' ↦ absurd hp' List.not_mem_nil
    have M4 := M3.trans_keep M4
    have h0 : (reg s3.data .rbp).toNat % 256 = 0 := (bpl_zero hl.2.1.1).mpr rfl
    rw [b3, hbp] at h0
    obtain rfl := (h4.resolve_left fun h ↦ h.1 h0).2
    exact last (by simpa [frOf] using M4) hl.2.2 ((rg .rbp a3).trans b3) r4
  · obtain ⟨M4, -, rg, -⟩ := seg_leaf H hAr hS M3.kept hA (none_extra H _) M3.sub hl (f' := recFrame) (o := 8) a2 (by omega) a1 fun p hp' ↦ absurd hp' List.not_mem_nil
    have M4 := M3.trans_keep M4
    have h0 := mt (bpl_zero hl.2.1.1).mp (by decide)
    have h0 : (reg s3.data .rbp).toNat % 256 ≠ 0 := h0
    rw [b3, hbp] at h0
    have h4 := (h4.resolve_right fun h ↦ h0 h.1).2
    obtain ⟨B1, B2, rfl, e1, e2⟩ := List.map_eq_append_iff.mp h4
    refine free_one hp hfree H hAr hSr (x := (8279, 184, 464, 8283)) (by decide) (B := B1) (D := B2 ++ (Br ++ K)) (by simpa [frOf] using M4) (fun b hb ↦ by simp [hb]) e1 hl.2.2 r4 fun s5 σ5 M5 p5 b5 r5 ↦ ?_
    refine free_one hp hfree H hAr hSr (x := (8283, 496, 504, 8288)) (by decide) M5 (fun b hb ↦ by simp [hb]) e2 p5 r5 fun s6 σ6 M6 p6 b6 r6 ↦ ?_
    exact last M6 p6 ((b6 _ (by simp)).trans ((b5 _ (by simp)).trans ((rg .rbp a3).trans b3))) r6

end

#guard_axioms frees_return

end

end ProverAsm.Whir.Rec.Return
