module

public import ProverAsm.Whir.Rec.Commit.Root4
public import ProverAsm.Whir.Rec.Commit.EqCall
import all ProverAsm.Whir.Rec.Commit.Walks3
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# A level's next commitment: the point's equality table

- `got_readOk`: a word of the GOT as a region that a walk reads.
- `root_eq` (2833 to 2838): `eq_table` of the point, at `2104(%rsp)`.
- `root_free` (2838 to 2842): the point's buffer is freed.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverX64V3Clmul.Mle.EqTab (EqTabPre EqTabPost)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts at directives 2833 and 2838: the point's capacity, buffer and length, and the GOT slot of `free`. -/
def gJ5 [Kraken.Labels] (m0 : MachineData) (cap n : Nat) (p : BitVec 64) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 30 => gotAddr "free"
  | 34 => BitVec.ofNat 64 cap
  | 35 => p
  | 36 => BitVec.ofNat 64 n
  | _ => 0

end

public section

section
variable [Host] {rt : Runtime} {S Sr Sc : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState}

/-- **A word of the GOT** at a cut. -/
theorem got_readOk (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) {f : Nat}
    (hk : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) {l : Label} (hl : l ∈ runtimeSyms) :
    ReadOk S 8 m0 st.data.dmem (gotAddr l, 8) ∧ WordAt st.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := by
  have hg : GotSlots σ' st.data.dmem := by
    obtain ⟨freed, -, hD, -⟩ := hk.run
    exact hD.1.2.2
  obtain ⟨h1, h2, -⟩ := hg.1 l hl
  refine ⟨⟨by show 0 < 8; decide, h2, h1.1, fun q hq ↦ ?_⟩, h1⟩
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  exact ⟨H.rt.2.2.2.2.2 l hl i hi, hE.arg.2.1 l hl i hi⟩

/-- **From 2833 to 2838: `eq_table`.** -/
theorem root_eq (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k)
    (hspec : ∀ X S σ lines D r, SpecOrAbort (Kraken.label! eqTableL) (EqTabPre rt S Sc σ X lines D r) (EqTabPost rt S σ X lines D r)) (hSr : Sr + (recFrame + 8) ≤ S) (hSc : 160 ≤ Sc)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) (hpc : st.pc = Host.addrOf (k + 2833)) (hr : Reaches s0 st)
    {z : List E} {p : BitVec 64} {cap : Nat} (hb : (p, 24 * cap) ∈ own) (w3136 : FrWord m0 3136 cap st.data) (w3144 : FrWord m0 3144 p.toNat st.data)
    (hv : ProverAsm.Statement.VecEAt (fun _ ↦ True) st.data.dmem (fr m0 3136) z) (h0 : 0 < z.length) (h59 : z.length < 59)
    (hstk : ProverX64V3Clmul.Mle.EqTab.frameSize + ProverX64V3Clmul.Mle.FillTab.stackFor z.length Sc ≤ Sr) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (lines'' : Nat → BitVec 64 × Nat) (buf : BitVec 64),
      CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines'' ((buf, 24 * 2 ^ z.length) :: own) st'.data →
      FrSame m0 recFrame frN (frOf [(0, 0, 8)] ++ [(2104, 2128)]) st.data.dmem st'.data.dmem → OwnSame ((a.ps, 288) :: own) st.data.dmem st'.data.dmem → st'.pc = Host.addrOf (k + 2838) → reg st'.data .rbx = p →
      VecHeld [(buf, 24 * 2 ^ z.length)] st'.data.dmem (fr m0 2104) (eqTable z).toList → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  obtain ⟨cap', ptr, u0, u8, u16, hle, h63, -, hz⟩ := vec_words hv
  have hcap : cap' = cap := by
    have h1 := usize_word u0
    have h2 : wordOf st.data.dmem (fr m0 3136) 8 = cap := w3136.2
    omega
  subst hcap
  have hptr : BitVec.ofNat 64 ptr = p := by
    have h1 := usize_word u8
    have h2 : wordOf st.data.dmem (fr m0 3144) 8 = p.toNat := w3144.2
    rw [fr_off 3136 8, h1] at h2
    rw [h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hptr] at hz
  have w3152 : FrWord m0 3152 z.length st.data := by
    have := ProverAsm.Bus.X64.wordAt_of_usizeAt u16
    rwa [← fr_off] at this
  refine walk0 (g := gJ5 m0 cap' z.length p) H hAr hS hp hk wJ5 rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨rfl, trivial⟩ hr ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact .inl rfl
  · intro w hw
    simp only [atJ5, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨rfl, rfl, by decide, w3144⟩
    · exact ⟨rfl, rfl, by decide, word_nat w3152⟩
  obtain ⟨hM1, frw, rg, rp⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
  have hpc1 : st1.pc = Kraken.label! eqTableL ∧ retOf st1.data = Host.addrOf (k + 2838) := hl.2.2
  have hbl := hk.la.2.2 _ (hk.own.live _ hb)
  have hz1 : ProverX64V3Clmul.Mle.EqEval.EsAt st1.data.dmem p z := fun i hi ↦ by
    have hag : ∀ j < 24, st1.data.dmem.get? (p + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) = st.data.dmem.get? (p + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) := fun j hj ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hM1.same _ hb _ (inRange_lt' (by omega))
    exact ProverX64V3Clmul.Mle.FillDbl.eAt_of_agree (hz i hi) hag
  refine eqTable_call hE hI htb hspec hSr hSc hM1.kept hpc1.1 hr1 (o := 2104) (by decide) hb (by omega) h0 h59 hstk hz1 (rp .rdi rfl) (rg .rsi rfl) (rg .rdx rfl) (fun st2 ha hr2 ↦ stop st2 (rec_sub eqTable_callee hr1 hpc1.1 hr2 ha))
    fun st2 σ'' lines'' buf hk2 hf2 ho2 hpc2 hsv he hr2 ↦ cont st2 σ'' lines'' buf hk2 (hM1.frame.trans hf2) ((ownSame_cons (fun b hb ↦ by obtain rfl := List.mem_singleton.mp hb; exact hM1.state) hM1.same).trans ho2) (hpc2.trans hpc1.2) ((hsv _ rfl).trans (rg .rbx rfl)) he hr2

/-- **From 2838 to 2842: the point's buffer is freed.** -/
theorem root_free (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (hspec : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) (hpc : st.pc = Host.addrOf (k + 2838)) (hr : Reaches s0 st)
    {p : BitVec 64} {cap : Nat} (hb : (p, 24 * cap) ∈ own) (w3136 : FrWord m0 3136 cap st.data) (rbx : reg st.data .rbx = p) {R : MachineState → Prop}
    {keep : List (BitVec 64 × Nat)} (hkeep : ∀ b ∈ keep, b ∈ own ∧ b ≠ (p, 24 * cap)) (hnd : keep.Nodup)
    (cont : ∀ (st' : MachineState) (σ'' : RtState), CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines' keep st'.data →
      FrSame m0 recFrame frN (frOf [(0, 0, 8)]) st.data.dmem st'.data.dmem → OwnSame ((a.ps, 288) :: keep) st.data.dmem st'.data.dmem → st'.pc = Host.addrOf (k + 2842) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  obtain ⟨hro, hgw⟩ := got_readOk hE H hk (l := "free") (by decide)
  have hA : Reads atJ6 recFrame 8 S m0 st.data.dmem (gJ5 m0 cap 0 p) [(gotAddr "free", 8)] := ⟨rfl, fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hro, List.pairwise_singleton _ _, by decide⟩
  have hbl := hk.la.2.2 _ (hk.own.live _ hb)
  have hcap : 0 < 24 * cap ∧ 24 * cap ≤ 2 ^ 64 := ⟨hbl.2.2.2.2.1, by have : p.toNat + 24 * cap ≤ 2 ^ 64 := hbl.2.1; omega⟩
  refine ro_walk H hAr hA hk hS hp wJ6 hpc ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ hr ?_
  · intro q hq
    simp only [atJ6, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 0]
      exact hk.rsp.trans (by unfold slot; simp)
    · exact rbx
  · intro w hw hw0
    simp only [atJ6, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨rfl, by decide, word_nat w3136⟩
    · exact absurd hw0 (by decide)
  · intro w hw hw0
    simp only [atJ6, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact absurd rfl hw0
    · intro i hi
      have := known_word (d := st.data) hgw hi
      show st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 (0 + i)) = _
      rw [Nat.zero_add]
      exact this
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    rfl
  · exact fun p hp' ↦ absurd hp' List.not_mem_nil
  · exact ⟨trivial, rfl, trivial⟩
  refine ⟨fun _ h _ ↦ ?_, fun st1 hl hr1 ↦ ?_, trivial⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (BitVec.ofNat 64 cap) (BitVec.ofNat 64 0) = true := h.2.1.1
    rw [ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by decide)] at h
    have := of_decide_eq_true h
    omega
  have hpc1 : st1.pc = Kraken.label! "free" ∧ retOf st1.data = Host.addrOf (k + 2842) := hl.2.2
  have hM1 := (Mid.start hk).leaf H hAr hS hA hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
  have g1 : reg st1.data .rdi = p := hl.1.regs .rdi _ rfl
  refine lib_step (hspec σ' (24 * cap)) hpc1.1 (free_pre H hAr hM1.kept (by decide) (by decide) hSr hb g1) hr1 fun st2 hpc2 hsp2 hq _ hr2 ↦ ?_
  obtain ⟨σ'', h1, h2, h3, -⟩ := free_back H hAr hM1.kept (by decide) hSr hb g1 hq.1 hq.2 (rsp_back H hM1.kept hS hsp2) hkeep hnd
  exact cont st2 σ'' h1 (by simpa only [List.append_nil, List.nil_append] using hM1.frame.trans h2) ((ownSame_cons (fun b hb ↦ by obtain rfl := List.mem_singleton.mp hb; exact hM1.state) (hM1.same.sub fun b hb ↦ (hkeep b hb).1)).trans h3) (hpc2.trans hpc1.2) hr2

end

end

end ProverAsm.Whir.Rec.Commit
