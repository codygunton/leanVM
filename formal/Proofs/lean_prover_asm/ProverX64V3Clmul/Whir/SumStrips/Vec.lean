module

public import ProverX64V3Clmul.Whir.SumStrips.Calls
public import ProverAsm.Runtime.AtomicLoad
import all Kraken.X64.Semantics

/-!
# The sparse transform's second pass: the two vector operations that the executor does not have

`vpackssdw` and `vmovmskps` build a mask of the claim's strips that no later branch reads, so only what they leave alone matters. `step268`, `step270`: each is
one step that changes one register. `hand`: the cut after such a step.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH)

public section

/-- **What such a step leaves**: RAX and the vector register `2` are new. -/
structure Hand (st st' : MachineState) : Prop where
  regs : ∀ r, r ≠ .rax → st'.data.regs.get64 r = st.data.regs.get64 r
  mem : st'.data.dmem = st.data.dmem
  df : st'.data.df = st.data.df
  vec : ∀ r, r ≠ .mm2 → st'.data.zmms.get512 r = st.data.zmms.get512 r
  high : (∀ j, 4 ≤ j → lane64 (st.data.zmms.get512 .mm2) j = 0) → ∀ j, 4 ≤ j → lane64 (st'.data.zmms.get512 .mm2) j = 0

theorem lane_high (v : BitVec 256) {j : Nat} (hj : 4 ≤ j) : lane64 (v.zeroExtend 512) j = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold lane64
  rw [BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge v _ (by omega)]
  simp

/-- A write of the vector register `2`, `256` bits wide. -/
theorem hand_ymm (m : MachineData) (pc pc' : Int64) (v : BitVec 256) : Hand ⟨m, pc⟩ ⟨m.setAvxReg (w := .W256) (.ymm .mm2) v, pc'⟩ := by
  refine ⟨fun _ _ ↦ rfl, rfl, rfl, fun r hr ↦ ?_, fun _ j hj ↦ ?_⟩
  · exact (get512_set512 m.zmms .mm2 r _).trans (ite_eq_right fun e ↦ hr e.symm)
  · exact (congrArg (lane64 · j) ((get512_set512 m.zmms .mm2 .mm2 _).trans (ite_eq_left rfl))).trans (lane_high v hj)

section
variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop} {st : MachineState}

/-- `vpackssdw`. -/
theorem step268 (hp : Placed code k) (hpc : st.pc = Host.addrOf (k + 268)) :
    step1Acc Rd Wr Host.exe st fun st' ↦ st'.pc = Host.addrOf (k + 269) ∧ Hand st st' := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  have hc : code[268]? = some (.instr (.avx .W64 .W256 (.vpackss .W16 (.avx (.ymm .mm2)) (.avx (.ymm .mm3)) (.avx (.ymm .mm2))))) := by decide +kernel
  refine step1Acc_of_interp (Cfg.placed_infix hp hc) ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx]
  exact ⟨rfl, hand_ymm m _ _ _⟩

/-- `vmovmskps`. -/
theorem step270 (hp : Placed code k) (hpc : st.pc = Host.addrOf (k + 270)) :
    step1Acc Rd Wr Host.exe st fun st' ↦ st'.pc = Host.addrOf (k + 271) ∧ Hand st st' := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  have hc : code[270]? = some (.instr (.avx .W64 .W256 (.vmovmsk .W32 (.low .rax .W32) (.ymm .mm2)))) := by decide +kernel
  refine step1Acc_of_interp (Cfg.placed_infix hp hc) ?_
  simp only [Directive.interp, Instr.interp, AvxOperation.interp]
  refine ⟨rfl, fun r hr ↦ ?_, rfl, rfl, fun _ _ ↦ rfl, id⟩
  cases r <;> first | rfl | exact absurd rfl hr

end

/-! ## The cut after the step -/

/-- No ghost from `80` on is in a value. -/
def low80 : Sym → Bool
  | .var i => Nat.blt i 80
  | .lit _ => true
  | .ptr _ _ => true
  | .label _ => true
  | .bin _ _ a b => low80 a && low80 b
  | .un _ _ a => low80 a
  | _ => false

theorem low80_eval [Kraken.Labels] {e e' : Env} (hv : ∀ i < 80, e.vars i = e'.vars i) (hg : ∀ r, e.base r = e'.base r) : ∀ {s : Sym}, low80 s = true → s.eval e = s.eval e'
  | .var i, h => by
    rw [low80] at h
    exact hv i (Nat.blt_eq.mp h)
  | .lit _, _ => rfl
  | .ptr r o, _ => by simp only [Sym.eval, hg r]
  | .label _, _ => rfl
  | .bin _ _ a b, h => by
    rw [low80, Bool.and_eq_true] at h
    simp only [Sym.eval, low80_eval hv hg h.1, low80_eval hv hg h.2]
  | .un _ _ a, h => by
    rw [low80] at h
    simp only [Sym.eval, low80_eval hv hg h]

theorem cV_low (i : Nat) : (cV i vt1).regs.all (fun p ↦ low80 p.2 && decide (p.1 ≠ .rax) && (cV i vt1).S.reg p.1 == some p.2) = true ∧
    (cV i vt1).words.all (fun w ↦ low80 w.v) = true ∧ (cV i vt1).bounds.all (fun p ↦ low80 p.1) = true := by
  have h : (cV 0 vt1).regs.all (fun p ↦ low80 p.2 && decide (p.1 ≠ .rax) && (cV 0 vt1).S.reg p.1 == some p.2) = true ∧
      (cV 0 vt1).words.all (fun w ↦ low80 w.v) = true ∧ (cV 0 vt1).bounds.all (fun p ↦ low80 p.1) = true := by decide +kernel
  exact h

variable {A : SumAt} {D : SumData} {c : Claim} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d : DataMem}

theorem sV {i : Nat} {vt : List (RegMm × Nat)} : Shape L [] [] (cV i vt) := Lay.cut_shape ..

/-- The ghosts after the step: the lanes of the new register. -/
def gV (g : Nat → BitVec 64) (x : BitVec 512) (j : Nat) : BitVec 64 := if 80 ≤ j ∧ j < 84 then lane64 x (j - 80) else g j

section
variable [Host] {k : Nat} {g : Nat → BitVec 64} {st st' : MachineState} {Q : (Nat → BitVec 64) → Prop}

theorem hand (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) {i j : Nat} (hQ : ∀ g', (∀ i < 80, g' i = g i) → Q g')
    (hA : AT A D c m S k bs d (cV i vt1) (fun _ _ ↦ True) g st) (hpc : st'.pc = Host.addrOf (k + j)) (h : Hand st st') :
    ∃ g', AT A D c m S k bs d (cV j vt1) (fun g _ ↦ Q g) g' st' := by
  have hok := hcl.ok hsg hcl.mapped
  have hC : ConOk (CX A D c m S bs d) L (Gj A D) := conOk hcl
  have hP := hA.p
  obtain ⟨l1, l2, l3⟩ := cV_low i
  have eg : ∀ i < 80, gV g (st'.data.zmms.get512 .mm2) i = g i := fun i hi ↦ ite_eq_right (by omega)
  have hsB : Shape L [] [] (cV j vt1) := sV
  have hbase : ∀ r, ((cV j vt1).envAt k (gV g (st'.data.zmms.get512 .mm2)) st'.data).base r = ((cV i vt1).envAt k g st.data).base r := fun r ↦ by
    have e : ((cV j vt1).regions (gV g (st'.data.zmms.get512 .mm2))) = (cV i vt1).regions g :=
      List.map_congr_left fun p hp ↦ congrArg (·, p.2) (eg p.1 (by
        have : ∀ p ∈ (cV i vt1).rs, p.1 < 80 := by show ∀ p ∈ (17, L.F + 8) :: (L.ro ++ [] ++ []), p.1 < 80; decide
        exact this p hp))
    show ((((cV j vt1).regions _)[r]?).map (·.1)).getD 0 = ((((cV i vt1).regions g)[r]?).map (·.1)).getD 0
    rw [e]
  have hev : ∀ {s : Sym}, low80 s = true → s.eval ((cV j vt1).envAt k (gV g (st'.data.zmms.get512 .mm2)) st'.data) = s.eval ((cV i vt1).envAt k g st.data) :=
    fun hs ↦ low80_eval eg hbase hs
  have hf : Fixed (CX A D c m S bs d).m0 L.F (gV g (st'.data.zmms.get512 .mm2)) :=
    ⟨fun r ↦ (eg _ (by cases r <;> decide)).trans (hA.fixed.regs r), (eg 16 (by decide)).trans hA.fixed.ret, by rw [eg 17 (by decide)]; exact hA.fixed.base⟩
  have hcon : ∀ j, 18 ≤ j → j < L.N → gV g (st'.data.zmms.get512 .mm2) j = Gj A D j := fun j h1 h2 ↦
    (eg j (Nat.lt_trans h2 (by decide))).trans (hP.con j h1 h2)
  have hmap : ∀ q, Fixs A D q → (st'.data.dmem.get? q).isSome := fun q hq ↦ by rw [h.mem]; exact hA.kept q (hok.fixMap q hq)
  have hreg : Regs (CX A D c m S bs d) L [] [] (gV g (st'.data.zmms.get512 .mm2)) := regs_of hC hcon (by simp) ⟨by simp, .nil⟩
  have hfre := hreg.fresh hok hf hsB (d := st'.data) hmap fun q hq ↦ by rw [h.mem]; exact hP.map q hq
  obtain ⟨hwf, hout⟩ := wf_new (k := k) hok hf hsB (fun i hi ↦ by rw [h.mem]; exact hA.kept _ (hok.frameMap hf hi)) hfre
  refine ⟨gV g (st'.data.zmms.get512 .mm2), hpc, hf, hwf, Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ by cases hq) (fun p hp ↦ ?_)
    (fun p hp ↦ ?_), by rw [h.mem]; exact hA.kept, by rw [h.mem]; exact hA.frame, hout, fun r hr ↦ (by cases hr),
    ⟨h.df.trans hP.df, hcon, fun q hq ↦ by rw [h.mem]; exact hP.fix q hq, fun q hq ↦ by rw [h.mem]; exact hP.map q hq, fun q h1 h2 ↦ by rw [h.mem]; exact hP.off q h1 h2,
      hQ _ eg⟩⟩
  · have h1 := List.all_eq_true.mp l1 p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact (h.regs _ (of_decide_eq_true h1.1.2)).trans ((hA.m.regs _ _ h1.2).trans (hev h1.1.1).symm)
  · have h1 := List.all_eq_true.mp l2 w hw
    refine Eq.trans ?_ (congrArg (fun v ↦ some (byteOf v i)) (hev h1).symm)
    rw [h.mem]
    exact (congrArg (fun b ↦ st.data.dmem.get? (b + BitVec.ofNat 64 (w.off + i))) (hbase w.r)).trans (hA.m.known w hw i hi)
  · refine (hbase p.2).trans (hA.m.labels p.1 p.2 ?_)
    have : ∀ p ∈ L.labs, L.labs.lookup p.1 = some p.2 := by decide
    exact this p hp
  · have hp : p ∈ vt1.map fun p ↦ (p.1, [Sym.var p.2, .var (p.2 + 1), .var (p.2 + 2), .var (p.2 + 3)]) := hp
    have hv : ∀ p ∈ vt1, p.1 ≠ .mm2 → ∀ l < 4, 84 ≤ p.2 + l := by decide
    have hl : ∀ p ∈ vt1, (cV i vt1).S.vreg p.1 = some [.var p.2, .var (p.2 + 1), .var (p.2 + 2), .var (p.2 + 3)] := by
      have h : ∀ p ∈ vt1, (cV 0 vt1).S.vreg p.1 = some [.var p.2, .var (p.2 + 1), .var (p.2 + 2), .var (p.2 + 3)] := by decide +kernel
      exact h
    obtain ⟨p, hpv, rfl⟩ := List.mem_map.mp hp
    have h0 := hA.m.vregs _ _ (hl p hpv)
    by_cases h2 : p.1 = .mm2
    · have e2 : p.2 = 80 := (by decide : ∀ p ∈ vt1, p.1 = .mm2 → p.2 = 80) p hpv h2
      have hi := h.high fun l hl ↦ by
        by_cases hl8 : 64 * l < 512
        · rw [← h2]
          refine (h0 l hl8).trans ?_
          match l, hl with
          | l + 4, _ => rfl
        · apply BitVec.eq_of_getLsbD_eq
          intro i hi
          unfold lane64
          rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_of_ge _ _ (show 512 ≤ _ by omega)]; simp
      intro l hl
      show lane64 (st'.data.zmms.get512 p.1) l = _
      rw [h2, e2]
      match l, hl with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      | l + 4, _ => exact hi (l + 4) (by omega)
    · intro l hl
      show lane64 (st'.data.zmms.get512 p.1) l = _
      rw [h.vec _ h2]
      refine (h0 l hl).trans ?_
      have hge := hv p hpv h2
      have e : ∀ l < 4, gV g (st'.data.zmms.get512 .mm2) (p.2 + l) = g (p.2 + l) := fun l hl ↦ ite_eq_right (by have := hge l hl; omega)
      match l, hl with
      | 0, _ => exact (e 0 (by decide)).symm
      | 1, _ => exact (e 1 (by decide)).symm
      | 2, _ => exact (e 2 (by decide)).symm
      | 3, _ => exact (e 3 (by decide)).symm
      | l + 4, _ => rfl
  · have h1 := List.all_eq_true.mp l3 p hp
    exact (congrArg (fun v : BitVec 64 ↦ v.toNat < p.2) (hev h1)).mpr (hA.m.bounds p.1 p.2 hp)

end

end

end ProverX64V3Clmul.Whir.SumStrips
