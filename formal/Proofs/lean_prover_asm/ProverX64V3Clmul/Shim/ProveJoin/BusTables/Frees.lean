module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Forms
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Walks
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The two `free`s of a sum

- `free_coeffs`: after the sum of the coefficients, the new form's buffer is freed; `Mid` has the registers then.
- `free_prods`: after the copy of the products, the new form's buffer is freed and the running form's number of products is the sum.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 4000

@[expose] public section

/-- The registers between the two sums: RBX has the number of products in the second copy. -/
structure Mid [Kraken.Labels] (c : Car) (b : Bool) (m : MachineData) : Prop where
  t : reg m .r15 = c.t
  p : reg m .rbp = c.p
  k : b = true → reg m .rbx = c.k
  free : reg m .r14 = (Kraken.label! "free").toBitVec
  len : reg m .r12 = c.len
  top : reg m (topR b) = c.l2
  low : ∀ j, 64 * j < 512 → lane64 (m.zmms.get512 .mm3) j = [c.l0, c.l1].getD j 0

end

public section

theorem sym_free : "free" ∈ runtimeSyms := by decide
theorem sym_memcpy : "memcpy" ∈ runtimeSyms := by decide

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop}
  {c : Car} {b : Bool}

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

omit H in
theorem allOf_nil {α : Type} {P : α → Prop} {l : List α} (h : AllOf P (l ++ [])) : AllOf P l := List.append_nil l ▸ h

/-- **A walk that writes only the frame** leaves the held blocks. -/
theorem Got.held (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) {rs : List (BitVec 64 × Nat)} {E : Env} {e : Exp} {st' : MachineState} (G : Got S m0 rs E k e st.data.dmem s0 st') (hl : (e.lim.all fun p ↦ Nat.beq p.1 0) = true) :
    OwnSame own st.data.dmem st'.data.dmem := fun d hd q hq ↦ G.off q (h.own_stk H hd hq) fun p hp h1 ↦ by
  have := Nat.beq_eq.mp (List.all_eq_true.mp hl p hp)
  omega

/-- The word of a GOT slot, for a template. -/
theorem got_word (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) {l : Label} (hl : l ∈ runtimeSyms) : WordAt st.data.dmem (gotAddr l + BitVec.ofNat 64 0) 8 (Kraken.label! l).toBitVec.toNat := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact (h.run.1.2.2.1 l hl).1

/-- **The new form's coefficients are freed.** -/
theorem free_coeffs (hfree : FreeSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (hpl : Placed peCode k) (hpc : st.pc = Host.addrOf (k + at2 b 5069 5210)) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data)
    (hs : Reaches s0 st) (hc : c.In b st.data) (h0 : c.cap ≠ 0) {z : Nat} (hb : (c.buf, z) ∈ own)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + at2 b 5078 5221) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' (own.filter (· ∉ [(c.buf, z)])) st'.data → Mid c b st'.data → FrSame m0 [(1680, 1696)] st.data.dmem st'.data.dmem →
      OwnSame (own.filter (· ∉ [(c.buf, z)])) st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine go H hpl h (okFree b) (c.ghosts 0 0 0 0 0 0 0 0 0 (gotAddr "free") 0) 0 (by cases b <;> decide) rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H h sym_free) (List.pairwise_singleton _ _) (.inl rfl) hs
    (allOf_nil (hc.regs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ trivial))
    ⟨got_word H h sym_free, trivial⟩ rfl ⟨rfl, trivial⟩ trivial (hc.vec ⟨rfl, rfl⟩) ⟨trivial, rfl, trivial⟩ (by cases b <;> decide) ⟨fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, trivial⟩
  · exact absurd ((isZ_iff G.conds.1).mp rfl) h0
  · have hregs := G.regs
    have w1 : WordAt st1.data.dmem (fr m0 1680) 8 c.l0.toNat := G.words.1
    have w2 : WordAt st1.data.dmem (fr m0 1688) 8 c.l1.toNat := G.words.2.1
    have hdi : reg st1.data .rdi = c.buf := by
      cases b
      · exact hregs.2.2.2.2.2.1
      · exact hregs.2.2.2.2.2.2.1
    have same1 := G.held H h rfl
    refine free_step H hfree hSr hk hb G.pc.1 hdi G.reach fun st2 σ'' hk2 A ↦ ?_
    have w1' := A.frame.word rfl (by omega) w1
    have w2' := A.frame.word rfl (by omega) w2
    have sv := A.regs
    refine go H hpl hk2 (okBack b) (c.ghosts 0 0 0 0 0 0 0 0 0 0 0) 0 (by cases b <;> decide) rfl (A.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) A.reach ?_ ⟨w1', w2', trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial⟩ (by cases b <;> decide)
      ⟨fun st3 G3 hk3 ↦ ?_, trivial⟩
    · cases b
      · obtain ⟨g1, g2, g3, g4, g5, -⟩ := hregs
        exact ⟨(sv .r15 rfl).trans g1, (sv .rbp rfl).trans g2, (sv .r14 rfl).trans g3, (sv .r12 rfl).trans g4, (sv .rbx rfl).trans g5, trivial⟩
      · obtain ⟨g1, g2, g0, g3, g4, g5, -⟩ := hregs
        exact ⟨(sv .r15 rfl).trans g1, (sv .rbp rfl).trans g2, (sv .rbx rfl).trans g0, (sv .r14 rfl).trans g3, (sv .r12 rfl).trans g4, (sv .r13 rfl).trans g5, trivial⟩
    · refine cont st3 σ'' G3.pc hk3 ?_ ((G.frame.trans (A.frame.trans G3.frame)).mono rfl) (fun d hd q hq ↦ ?_) G3.reach
      · have low : ∀ j, 64 * j < 512 → lane64 (st3.data.zmms.get512 .mm3) j = [c.l0, c.l1].getD j 0 := fun j hj ↦ (G3.vregs.1 j hj).trans (match j with
          | 0 => rfl
          | 1 => rfl
          | _ + 2 => rfl)
        have h3 := G3.regs
        cases b
        · obtain ⟨g1, g2, g3, g4, g5, -⟩ := h3
          exact ⟨g1, g2, fun h ↦ (by cases h), g3, g4, g5, low⟩
        · obtain ⟨g1, g2, g0, g3, g4, g5, -⟩ := h3
          exact ⟨g1, g2, fun _ ↦ g0, g3, g4, g5, low⟩
      · have hd' := (List.mem_filter.mp hd).1
        exact (G3.held H hk2 rfl d hd q hq).trans ((A.blocks d hd q hq).trans (same1 d hd' q hq))

/-- **The new form's products are freed**, and the running form has the sum of the numbers. -/
theorem free_prods (hfree : FreeSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (hpl : Placed peCode k) (hpc : st.pc = Host.addrOf (k + at2 b 5099 5241)) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data)
    (hs : Reaches s0 st) {t p pb : BitVec 64} {kf kg : Nat} (hkg : kg < 2 ^ 52) (r1 : reg st.data .r15 = t) (r2 : reg st.data .rbp = p) (r3 : reg st.data .r14 = (Kraken.label! "free").toBitVec) (r4 : reg st.data .r12 = BitVec.ofNat 64 kg)
    (r5 : reg st.data .r13 = fr m0 1344) (r6 : reg st.data .rbx = BitVec.ofNat 64 kf) (w1 : WordAt st.data.dmem (fr m0 112) 8 (BitVec.ofNat 64 kg).toNat) (w2 : WordAt st.data.dmem (fr m0 192) 8 pb.toNat)
    (hb : ∀ b ∈ prodBlock pb kg, b ∈ own)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + at2 b 5107 4908) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' (own.filter (· ∉ prodBlock pb kg)) st'.data → reg st'.data .r15 = t → reg st'.data .rbp = p → reg st'.data .r13 = fr m0 1344 →
      (b = false → reg st'.data .rbx = BitVec.ofNat 64 (kf + kg)) → WordAt st'.data.dmem (fr m0 360) 8 (BitVec.ofNat 64 (kf + kg)).toNat → FrSame m0 [(360, 368)] st.data.dmem st'.data.dmem → OwnSame (own.filter (· ∉ prodBlock pb kg)) st.data.dmem st'.data.dmem →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have e5 : ∀ {E : Env}, E.vars 35 = BitVec.ofNat 64 kg → E.vars 22 = BitVec.ofNat 64 kf → (ad (.var 35) (.var 22)).eval E = BitVec.ofNat 64 (kf + kg) := fun {E} h1 h2 ↦ by
    refine (bv_add64 _ _).trans ?_
    show E.vars 35 + E.vars 22 = _
    rw [h1, h2, ← BitVec.ofNat_add, Nat.add_comm]
  refine go H hpl h (okProds b) [t, p, 0, BitVec.ofNat 64 kg, BitVec.ofNat 64 kf, 0, pb, 0, 0, 0, 0, 0, 0, fr m0 1344, 0, 0, 0, BitVec.ofNat 64 kg] 0 (by cases b <;> decide) rfl hpc (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) hs
    ⟨r1, r2, r3, r4, r5, r6, trivial⟩ ⟨w1, w2, trivial⟩ rfl trivial trivial trivial ⟨trivial, rfl, trivial⟩ (by cases b <;> decide) ⟨fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, trivial⟩
  all_goals
    obtain ⟨g1, g2, g3, g4, gr⟩ := G.regs
    have w3 : WordAt st1.data.dmem (fr m0 360) 8 _ := G.words.1
    rw [e5 rfl rfl] at w3
    have same1 := G.held H h rfl
  · have hz : kg = 0 := (nat_eq (y := 0) (by omega) (by omega)).mp ((isE_iff G.conds.1).mp rfl)
    have hf : own.filter (· ∉ prodBlock pb kg) = own := List.filter_eq_self.mpr fun _ _ ↦ by simp [prodBlock, hz]
    exact cont st1 σ' G.pc (hf.symm ▸ hk) g1 g2 g3 (fun _ ↦ g4.trans (e5 rfl rfl)) w3 G.frame (hf.symm ▸ same1) G.reach
  · have hz : kg ≠ 0 := fun hz ↦ absurd ((isE_iff G.conds.1).mpr (by show BitVec.ofNat 64 kg = _; rw [hz]; rfl)) (by decide)
    have hp : prodBlock pb kg = [(pb, 40 * kg)] := ite_eq_right hz
    rw [hp] at hb cont
    refine free_step H hfree hSr hk (hb _ (List.mem_singleton.mpr rfl)) G.pc.1 gr.1 G.reach fun st2 σ'' hk2 A ↦ ?_
    have w3' := A.frame.word rfl (by omega) w3
    have sv := A.regs
    have same2 : OwnSame (own.filter (· ∉ [(pb, 40 * kg)])) st.data.dmem st2.data.dmem := fun d hd q hq ↦ (A.blocks d hd q hq).trans (same1 d (List.mem_filter.mp hd).1 q hq)
    have fr2 : FrSame m0 [(360, 368)] st.data.dmem st2.data.dmem := (G.frame.trans A.frame).mono rfl
    cases b
    · exact cont st2 σ'' (A.pc.trans G.pc.2) hk2 ((sv .r15 rfl).trans g1) ((sv .rbp rfl).trans g2) ((sv .r13 rfl).trans g3) (fun _ ↦ (sv .rbx rfl).trans (g4.trans (e5 rfl rfl))) w3' fr2 same2 A.reach
    · refine go H hpl hk2 okJmp [t, p, fr m0 1344] 0 (by decide) rfl (A.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) A.reach
        ⟨(sv .r15 rfl).trans g1, (sv .rbp rfl).trans g2, (sv .r13 rfl).trans g3, trivial⟩ trivial rfl trivial trivial trivial ⟨trivial, trivial⟩ (by decide) ⟨fun st3 G3 hk3 ↦ ?_, trivial⟩
      obtain ⟨j1, j2, j3, -⟩ := G3.regs
      exact cont st3 σ'' G3.pc hk3 j1 j2 j3 (fun h ↦ absurd h (by decide)) (G3.frame.word rfl (by omega) w3') ((fr2.trans G3.frame).mono rfl) (fun d hd q hq ↦ (G3.held H hk2 rfl d hd q hq).trans (same2 d hd q hq)) G3.reach

#guard_axioms free_coeffs
#guard_axioms free_prods

end

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
