module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Src
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Walks
import ProverAsm.Runtime.Fragment
import ProverAsm.Bus.X64.Sret.Bufs
import ProverAsm.Heavy

/-!
# The three calls of `scaled` for a table

`first_form`: from the head of the loop to the return of the first call. `second_form`: the first form goes to 320 of the frame, the second is scaled. `third_form`: after the first sum, the third is scaled.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Contract.Bus.TableInputs
open ProverAsm.Model.Bus.Balance (BusForm)
open LeanVM.Parameters

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 4000

public section

theorem nat_word {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hv : v < 2 ^ 64) : WordAt d a 8 (BitVec.ofNat 64 v).toNat := by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem ptr_word [Host] {E : Env} {r o : Nat} {p a : BitVec 64} {d : DataMem} (hb : E.base r = p) (h : WordAt d a 8 (p + BitVec.ofNat 64 o).toNat) : WordAt d a 8 ((Sym.ptr r (o : Int)).eval E).toNat := by rwa [ptr_eval E r o hb]

theorem formP_eval [Kraken.Labels] {E : Env} {g t : Nat} {p : BitVec 64} (h : E.vars g = p) : (formP g t).eval E = p + BitVec.ofNat 64 (72 * t) := by
  subst h
  unfold formP
  split
  · rename_i h
    subst h
    exact (BitVec.add_zero _).symm
  · exact bv_add64 _ _

theorem addC_false {x y : Nat} (h : x + y < 2 ^ 64) : CmpOp.addC.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = false := by
  show (((BitVec.setWidth 64 (BitVec.ofNat 64 x) + BitVec.setWidth 64 (BitVec.ofNat 64 y)).toNat : Int) != ((BitVec.setWidth 64 (BitVec.ofNat 64 x)).toNat : Int) + ((BitVec.setWidth 64 (BitVec.ofNat 64 y)).toNat : Int)) = false
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, ← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp

theorem lit_eval [Kraken.Labels] (E : Env) (n : Nat) : (Sym.lit n).eval E = BitVec.ofNat 64 n := rfl

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own base : List (BitVec 64 × Nat)} {k t : Nat} {s0 st : MachineState} {R : MachineState → Prop} {L : LoopIn}

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- The three words of weight `l`. -/
theorem weight_words {d : DataMem} (Z : Src m0 base L d) {l : Nat} (hl : l < 3) {j : Nat} (hj : j < 3) : WordAt d (limbAt L.pow l j) 8 (lim (L.w l) j).toNat := by
  have := limbs_at Z.powers.2 l hl j hj
  rwa [show [L.w 0, L.w 1, L.w 2].getD l 0 = L.w l by interval_cases l <;> rfl] at this

/-- **The first form's call**, from the head of the loop. -/
theorem first_form (hsc : ScaledSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (hpl : Placed peCode k) (Ro : ScaledRo S σ T pool wp tb cell sc blocks rw m0) (N : Nums L) (stop : ∀ c st', Reaches s0 c → c.pc = Kraken.label! scaledLabel → Reaches c st' → Runtime.AllocAbort st' → R st')
    (ht : t < 6) (hpc : st.pc = Host.addrOf (k + 4935)) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (hs : Reaches s0 st) (hsub : ∀ b ∈ base, b ∈ own) (Z : Src m0 base L st.data.dmem)
    (r1 : reg st.data .rbx = L.spans) (r2 : reg st.data .rdi = L.pow) (r3 : reg st.data .r13 = fr m0 1344) (r4 : reg st.data .r12 = fr m0 848) (r5 : reg st.data .r15 = BitVec.ofNat 64 t)
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (cp' pp' : BitVec 64), st'.pc = Host.addrOf (k + 4959) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' (formBlocks cp' (L.wid t) pp' (L.form 0 t).prods.length ++ own) st'.data →
      reg st'.data .r13 = fr m0 1344 → reg st'.data .r12 = fr m0 848 → reg st'.data .r14 = BitVec.ofNat 64 (L.tau t) → reg st'.data .r15 = BitVec.ofNat 64 t → reg st'.data .rbx = BitVec.ofNat 64 (L.wid t) → reg st'.data .rbp = BitVec.ofNat 64 (L.sta t) →
      FrWords m0 st'.data.dmem 1344 (formWords (L.wid t) cp' (L.form 0 t).prods.length pp' (L.form 0 t).prods.length (L.sum t 0).constant) → FormData st'.data.dmem (L.form 0 t).prods.length cp' pp' (L.sum t 0) →
      FrSame m0 loopW st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have m1 := hsub _ Z.spans.1
  have m2 := hsub _ Z.powers.1
  have hne : (L.spans, 96) ≠ (L.pow, 72) := fun e ↦ by have := congrArg Prod.snd e; simp at this
  have n1 := N.span t ht
  have n2 := N.cols
  have n3 := N.tau t ht
  obtain ⟨p1, p2⟩ := Z.spans.2 t ht
  have spl : ∀ t < 6, ((limOk 0 (eHead t) = true ∧ ((cHead t).words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true) ∧ ((eHead t).all fun e ↦ e.words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true) := by decide
  refine go H hpl h (okHead t ht) [L.spans, L.pow, BitVec.ofNat 64 L.cols, BitVec.ofNat 64 (L.tau t), L.P 0, BitVec.ofNat 64 (L.sta t), BitVec.ofNat 64 (L.wid t), lim (L.w 0) 0, lim (L.w 0) 1, lim (L.w 0) 2] 0 (spl t ht).1.1 rfl hpc
    (fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact own_seen H h m1
      · rw [List.mem_singleton.mp hr]; exact own_seen H h m2)
    (List.pairwise_cons.mpr ⟨fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact own_apart h m1 m2 hne, List.pairwise_singleton _ _⟩) (.inl rfl) hs
    ⟨r1.trans (BitVec.add_zero _).symm, r2.trans (BitVec.add_zero _).symm, r3.trans (fp_eval H rfl 1344).symm, r4.trans (fp_eval H rfl 848).symm, r5, trivial⟩
    ⟨nat_word Z.cols (by omega), Z.lens 136 (by simp), nat_word (Z.taus t ht) n3, Z.p0, nat_word p1 (by omega), nat_word p2 (by omega), weight_words H Z (l := 0) (by omega) (j := 0) (by omega), weight_words H Z (l := 0) (by omega) (j := 1) (by omega), weight_words H Z (l := 0) (by omega) (j := 2) (by omega), trivial⟩
    (spl t ht).1.2 trivial trivial trivial ⟨trivial, trivial, rfl, trivial⟩ (spl t ht).2 ⟨fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, trivial⟩
  · exact absurd (G.conds.1.symm.trans (addC_false (by omega))) (by decide)
  · refine absurd ((isG_iff G.conds.1).mp rfl) ?_
    show ¬ (BitVec.ofNat 64 L.cols).toNat < (BinOp.add.apply .W64 (BitVec.ofNat 64 (L.sta t)) (BitVec.ofNat 64 (L.wid t))).toNat
    rw [add_nat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := G.regs
    have same1 := G.held H h rfl
    have f1 : FrSame m0 [(848, 872)] st.data.dmem st1.data.dmem := G.frame.mono rfl
    have Z1 := Z.keep (f1.mono rfl) (fun b hb ↦ same1 b (hsub b hb)) fun b hb ↦ (own_live h (hsub b hb)).2.1
    obtain ⟨w1, w2, w3, -⟩ := G.words
    refine form_call H (l := 0) hsc hSr Ro N hk G.pc.1 G.reach (stop st1 · G.reach G.pc.1) hsub Z1 (by omega) ht (g7.trans (fp_eval H rfl 1344)) (g8.trans (formP_eval rfl)) (g9.trans (fp_eval H rfl 848)) (fun j hj ↦ by interval_cases j; exacts [w1, w2, w3]) fun st2 σ2 cp' pp' hk2 A2 F2 D2 ↦ ?_
    have sv := A2.regs
    exact cont st2 σ2 cp' pp' (A2.pc.trans G.pc.2) hk2 ((sv .r13 rfl).trans (g5.trans (fp_eval H rfl 1344))) ((sv .r12 rfl).trans (g6.trans (fp_eval H rfl 848))) ((sv .r14 rfl).trans g4) ((sv .r15 rfl).trans g1) ((sv .rbx rfl).trans g3)
      ((sv .rbp rfl).trans g2) F2 D2 ((f1.trans A2.frame).mono rfl) (fun b hb q hq ↦ (A2.blocks b hb q hq).trans (same1 b hb q hq)) A2.reach

/-- **The second form's call**: the first form goes to 320 of the frame. -/
theorem second_form (hsc : ScaledSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (hpl : Placed peCode k) (Ro : ScaledRo S σ T pool wp tb cell sc blocks rw m0) (N : Nums L) (stop : ∀ c st', Reaches s0 c → c.pc = Kraken.label! scaledLabel → Reaches c st' → Runtime.AllocAbort st' → R st')
    (ht : t < 6) (hpc : st.pc = Host.addrOf (k + 4959)) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (hs : Reaches s0 st) (hsub : ∀ b ∈ base, b ∈ own) (Z : Src m0 base L st.data.dmem)
    (r1 : reg st.data .r13 = fr m0 1344) (r2 : reg st.data .r12 = fr m0 848) (r3 : reg st.data .r14 = BitVec.ofNat 64 (L.tau t)) (r4 : reg st.data .r15 = BitVec.ofNat 64 t) (r5 : reg st.data .rbx = BitVec.ofNat 64 (L.wid t)) (r6 : reg st.data .rbp = BitVec.ofNat 64 (L.sta t))
    {cap kf : Nat} {cp pp : BitVec 64} {c : E} (F : FrWords m0 st.data.dmem 1344 (formWords (L.wid t) cp cap pp kf c))
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (cp' pp' : BitVec 64), st'.pc = Host.addrOf (k + 4983) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' (formBlocks cp' (L.wid t) pp' (L.form 1 t).prods.length ++ own) st'.data →
      reg st'.data .r15 = BitVec.ofNat 64 t → reg st'.data .rbp = BitVec.ofNat 64 (L.sta t) → FrWords m0 st'.data.dmem 320 (formWords (L.wid t) cp cap pp kf c) →
      WordAt st'.data.dmem (fr m0 104) 8 (BitVec.ofNat 64 (L.tau t)).toNat → WordAt st'.data.dmem (fr m0 160) 8 (BitVec.ofNat 64 (L.wid t)).toNat →
      FrWords m0 st'.data.dmem 1344 (formWords (L.wid t) cp' (L.form 1 t).prods.length pp' (L.form 1 t).prods.length (scaledForm (L.form 1 t) (L.w 1)).constant) → FormData st'.data.dmem (L.form 1 t).prods.length cp' pp' (scaledForm (L.form 1 t) (L.w 1)) →
      FrSame m0 loopW st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have m2 := hsub _ Z.powers.1
  have n1 := N.span t ht
  have n2 := N.cols
  have spl : ∀ t < 6, ((limOk 0 (eFst t) = true ∧ ((cFst t).words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true) ∧ ((eFst t).all fun e ↦ e.words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true) := by decide
  refine go H hpl h (okFst t ht) [L.pow, BitVec.ofNat 64 (L.tau t), BitVec.ofNat 64 (L.wid t), BitVec.ofNat 64 (L.sta t), L.P 1, 0, 0, lim (L.w 1) 0, lim (L.w 1) 1, lim (L.w 1) 2, 0, 0,
      BitVec.ofNat 64 (L.wid t), cp, BitVec.ofNat 64 (L.wid t), BitVec.ofNat 64 cap, pp, BitVec.ofNat 64 kf, lim c 0, lim c 1, lim c 2] 0 (spl t ht).1.1 rfl hpc
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact own_seen H h m2) (List.pairwise_singleton _ _) (.inl rfl) hs ⟨r1.trans (fp_eval H rfl 1344).symm, r2.trans (fp_eval H rfl 848).symm, r3, r4, r5, r6, trivial⟩
    (allOf_append (allOf_append (fws_in F fun i hi ↦ ?_) ⟨Z.lens 72 (by simp), Z.p1, ptr_word (o := 24) (by rfl) Z.pow1, trivial⟩)
      ⟨weight_words H Z (l := 1) (by omega) (j := 0) (by omega), weight_words H Z (l := 1) (by omega) (j := 1) (by omega), weight_words H Z (l := 1) (by omega) (j := 2) (by omega), trivial⟩)
    (spl t ht).1.2 trivial trivial trivial ⟨trivial, rfl, trivial⟩ (spl t ht).2 ⟨fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, trivial⟩
  · have hi : i < 9 := hi
    interval_cases i <;> rfl
  · have e : BitVec.ofNat 64 (L.wid t) = BitVec.ofNat 64 18446744073709551615 := (isE_iff G.conds.1).mp rfl
    exact absurd ((nat_eq (by omega) (by omega)).mp e) (by omega)
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, -⟩ := G.regs
    have same1 := G.held H h rfl
    have f1 : FrSame m0 loopW st.data.dmem st1.data.dmem := G.frame.mono rfl
    have Z1 := Z.keep f1 (fun b hb ↦ same1 b (hsub b hb)) fun b hb ↦ (own_live h (hsub b hb)).2.1
    have hW := G.words
    obtain ⟨w1, w2, w3, x0, x1, x2, x3, x4, x5, x6, x7, x8, w4, w5, -⟩ := hW
    have F1 : FrWords m0 st1.data.dmem 320 (formWords (L.wid t) cp cap pp kf c) := frWords_nine x0 x1 x2 x3 x4 x5 x6 x7 x8
    have w4 : WordAt st1.data.dmem (fr m0 104) 8 (BitVec.ofNat 64 (L.tau t)).toNat := w4
    have w5 : WordAt st1.data.dmem (fr m0 160) 8 (BitVec.ofNat 64 (L.wid t)).toNat := w5
    refine form_call H (l := 1) hsc hSr Ro N hk G.pc.1 G.reach (stop st1 · G.reach G.pc.1) hsub Z1 (by omega) ht (g5.trans (fp_eval H rfl 1344)) (g6.trans (formP_eval rfl)) (g7.trans (fp_eval H rfl 848)) (fun j hj ↦ by interval_cases j; exacts [w1, w2, w3]) fun st2 σ2 cp' pp' hk2 A2 F2 D2 ↦ ?_
    have sv := A2.regs
    exact cont st2 σ2 cp' pp' (A2.pc.trans G.pc.2) hk2 ((sv .r15 rfl).trans g1) ((sv .rbp rfl).trans g2) (F1.keep A2.frame rfl (by show 320 + 72 ≤ 2888; omega)) (A2.frame.word rfl (by omega) w4) (A2.frame.word rfl (by omega) w5) F2 D2
      ((f1.trans A2.frame).mono rfl) (fun b hb q hq ↦ (A2.blocks b hb q hq).trans (same1 b hb q hq)) A2.reach

/-- **The third form's call**, after the first sum. -/
theorem third_form (hsc : ScaledSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (hpl : Placed peCode k) (Ro : ScaledRo S σ T pool wp tb cell sc blocks rw m0) (N : Nums L) (stop : ∀ c st', Reaches s0 c → c.pc = Kraken.label! scaledLabel → Reaches c st' → Runtime.AllocAbort st' → R st')
    (ht : t < 6) (hpc : st.pc = Host.addrOf (k + 5107)) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (hs : Reaches s0 st) (hsub : ∀ b ∈ base, b ∈ own) (Z : Src m0 base L st.data.dmem)
    {v : BitVec 64} (r1 : reg st.data .r13 = fr m0 1344) (r4 : reg st.data .r15 = BitVec.ofNat 64 t) (r5 : reg st.data .rbx = v) (r6 : reg st.data .rbp = BitVec.ofNat 64 (L.sta t))
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (cp' pp' : BitVec 64), st'.pc = Host.addrOf (k + 5125) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' (formBlocks cp' (L.wid t) pp' (L.form 2 t).prods.length ++ own) st'.data →
      reg st'.data .r15 = BitVec.ofNat 64 t → reg st'.data .rbp = BitVec.ofNat 64 (L.sta t) → reg st'.data .rbx = v →
      FrWords m0 st'.data.dmem 1344 (formWords (L.wid t) cp' (L.form 2 t).prods.length pp' (L.form 2 t).prods.length (scaledForm (L.form 2 t) (L.w 2)).constant) → FormData st'.data.dmem (L.form 2 t).prods.length cp' pp' (scaledForm (L.form 2 t) (L.w 2)) →
      FrSame m0 [(848, 872), (1344, 1416)] st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have m2 := hsub _ Z.powers.1
  have spl : ∀ t < 6, ((limOk 0 (eThd t) = true ∧ ((cThd t).words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true) ∧ ((eThd t).all fun e ↦ e.words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true) := by decide
  refine go H hpl h (okThd t ht) [L.pow, BitVec.ofNat 64 (L.sta t), v, 0, L.P 2, 0, 0, lim (L.w 2) 0, lim (L.w 2) 1, lim (L.w 2) 2] 0 (spl t ht).1.1 rfl hpc
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact own_seen H h m2) (List.pairwise_singleton _ _) (.inl rfl) hs ⟨r1.trans (fp_eval H rfl 1344).symm, r4, r6, r5, trivial⟩
    ⟨Z.lens 288 (by simp), Z.three, Z.p2, ptr_word (o := 48) (by rfl) Z.pow2, weight_words H Z (l := 2) (by omega) (j := 0) (by omega), weight_words H Z (l := 2) (by omega) (j := 1) (by omega), weight_words H Z (l := 2) (by omega) (j := 2) (by omega), trivial⟩
    (spl t ht).1.2 trivial trivial trivial ⟨rfl, trivial⟩ (spl t ht).2 ⟨fun st1 G hk ↦ ?_, trivial⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, -⟩ := G.regs
  have same1 := G.held H h rfl
  have f1 : FrSame m0 [(848, 872)] st.data.dmem st1.data.dmem := G.frame.mono rfl
  have Z1 := Z.keep (f1.mono rfl) (fun b hb ↦ same1 b (hsub b hb)) fun b hb ↦ (own_live h (hsub b hb)).2.1
  obtain ⟨w1, w2, w3, -⟩ := G.words
  refine form_call H (l := 2) hsc hSr Ro N hk G.pc.1 G.reach (stop st1 · G.reach G.pc.1) hsub Z1 (by omega) ht (g6.trans (fp_eval H rfl 1344)) (g7.trans (formP_eval rfl)) (g8.trans (fp_eval H rfl 848)) (fun j hj ↦ by interval_cases j; exacts [w1, w2, w3]) fun st2 σ2 cp' pp' hk2 A2 F2 D2 ↦ ?_
  have sv := A2.regs
  exact cont st2 σ2 cp' pp' (A2.pc.trans G.pc.2) hk2 ((sv .r15 rfl).trans g1) ((sv .rbp rfl).trans g2) ((sv .rbx rfl).trans g3) F2 D2 ((f1.trans A2.frame).mono rfl) (fun b hb q hq ↦ (A2.blocks b hb q hq).trans (same1 b hb q hq)) A2.reach

end

#guard_axioms first_form
#guard_axioms second_form
#guard_axioms third_form

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
