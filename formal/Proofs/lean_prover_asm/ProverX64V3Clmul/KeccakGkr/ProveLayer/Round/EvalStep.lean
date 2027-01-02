module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.EvalWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.PadLoop
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# The pass's sums in the field (x86-64)

`PassedCut.evals`: from `7538` to `7776`: the eight sums, evaluated at the layer's point, are in registers (`Evd`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees
open ToRound
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- Value `q` of the pass. -/
def valP (a : LayerArgs) (i : Nat) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (q : Nat) : E := evalSums x.s (passS a i x ch tw padsW ⟨q % 8, Nat.mod_lt _ (by decide)⟩)

/-- **The first `q` sums are evaluated**: their low limbs are in vector registers, the high ones in registers, of value `0` at `96`. Conditions not shown together. -/
structure Evd [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (pw eb : BitVec 64) (q : Nat) (m : MachineData) : Prop extends PassedCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb m where
  regs : 0 < q → q < 8 → reg m .rdx = P.eval + 16#64 ∧ reg m .rsi = 442368#64
  rax : 1 < q → q < 7 → reg m .rax = lf m0 2504
  lows : ∀ p < q, lane64 (m.zmms.get512 (evV p)) 0 = (toF (valP a i x ch tw padsW p)).c0 ∧ lane64 (m.zmms.get512 (evV p)) 1 = (toF (valP a i x ch tw padsW p)).c1
  highs : ∀ p < q, 0 < p → reg m (evR p) = (toF (valP a i x ch tw padsW p)).c2
  high0 : 0 < q → FW m0 m 96 (toF (valP a i x ch tw padsW 0)).c2.toNat

end

public section

section
variable [Host] {k S : Nat} {rt : Runtime} {a : LayerArgs} {i : Nat} {m0 m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {tw : TailStateW}
  {padsW : Array WRow} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {pw eb : BitVec 64} {q : Nat} {st : MachineState}

/-- A place of the frame is aligned to `32` bytes. -/
theorem align32 {c : LCall} (he : LEntry c) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {m : MachineData} {o : Nat} (ho : o % 32 = 16) (h2 : o < 74480) :
    ((alignFactAt 0 o 32).1.eval (LEnv m c.dc rs ro ret)).toNat < (alignFactAt 0 o 32).2 := by
  refine align_eval (o := o) (k := 5) (b := c.l) (sz := 74480) rfl rfl (by decide) ?_
  have h1 := he.l_ok.2.1
  have : (c.l + BitVec.ofNat 64 o).toNat = c.l.toNat + o := he.frameOk.1.base_add (o := o) h2
  rw [this]; omega

theorem PassedCut.eff (H : PassedCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb m) {W : List (Nat × Nat)} (E : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) W m.dmem m'.dmem) (hW : offR (ftR ++ [(2432, 3008)]) W = true)
    (hB : Base (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ 16 m') : PassedCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb m' :=
  ⟨hB, H.keep.eff (foldK_allK E) (List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_left _ hab)),
    SumsF.keep (c := a.call rt S m0) H.sums E (List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_right ftR hab))⟩

/-- **One sum more.** -/
theorem Evd.step (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hq : q < 8) (H : Evd rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb q st.data) (hpc : st.pc = Host.addrOf (k + evP q)) :
    Eventually (step1 Host.exe) (fun st' ↦ Evd rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb (q + 1) st'.data ∧ st'.pc = Host.addrOf (k + evP (q + 1))) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hKb : ∀ b ∈ foldK a i P ch tw pw eb, KeptB (a.call rt S m0) (foldBl a i P ch tw pw eb) b := foldK_kept fun _ h ↦ h
  have hb : (P.eval, 442368) ∈ foldBl a i P ch tw pw eb := by simp [foldBl, Ptrs3.blocks]
  set env := sE st.data (a.call rt S m0) [] [] [(P.eval, 442368)] (Host.addrOf (k + 0)).toBitVec with hEnv
  have hb1 : env.base 1 = P.eval := Env.base_eq (n := 442368) rfl
  have hq8 : q % 8 = q := Nat.mod_eq_of_lt hq
  have hv : ∀ t, 8 * t < 72 → (zW (2448 + 72 * q) t).eval env = BitVec.ofNat 64 (passS a i x ch tw padsW ⟨q % 8, Nat.mod_lt _ (by decide)⟩ t) := fun t ht ↦ by
    have ht : t < 9 := by omega
    show env.load 0 (2448 + 72 * q + 8 * t) 8 = _
    have := H.sums (9 * q + t) (by omega)
    rw [show (⟨(9 * q + t) / 9 % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨q % 8, Nat.mod_lt _ (by decide)⟩ from Fin.ext (by show (9 * q + t) / 9 % 8 = q % 8; omega), show (9 * q + t) % 9 = t by omega] at this
    rw [show 2448 + 72 * q + 8 * t = (2432 + 8 * (9 * q + t)) + 16 by omega]
    exact fl_eval (c := a.call rt S m0) this
  have hev : EvalAt env.mem0 (env.base 1) x.s 72 := by rw [hb1]; exact H.keep.held.roundOk.eval
  refine H.pt.walkS hp he hpc 0 (fx := []) (w := []) (r := [(P.eval, 442368)]) (evRun hq) rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ no h) (fun b h ↦ List.mem_singleton.mp h ▸ H.pt.run.block_reg he hb) .nil
    (fun _ h ↦ no h) (Cfg.allOf_of_forall fun p hp' ↦ ?_) trivial trivial ?_ (Cfg.allOf_of_forall fun p hp' ↦ ?_) fun T hT s1 W p1 L1 ↦ ?_
  · unfold evK at hp'
    split at hp'
    · cases hp'
    · rename_i h0
      obtain ⟨r1, r2⟩ := H.regs (by omega) hq
      rcases List.mem_append.mp hp' with hp' | hp'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl
        · refine r1.trans ?_
          show _ = env.base 1 + BitVec.ofInt 64 16
          rw [hb1]; rfl
        · exact r2
      · split at hp'
        · cases hp'
        · obtain rfl := List.mem_singleton.mp hp'
          refine (H.rax (by omega) (by omega)).trans ((lf_eq (a.call rt S m0) 2504).trans ?_)
          exact (ev_ptr0 (c := a.call rt S m0) 2520).symm
  · split
    · exact ⟨kn_fr (c := a.call rt S m0) (o := 1152) (v := 72#64) H.keep.held.roundOk.lens.1, kn_fr (c := a.call rt S m0) (o := 1144) (v := (Sym.ptr 1 0).eval env) (by
        rw [show (Sym.ptr 1 0).eval env = P.eval from (BitVec.add_zero _).trans hb1]; exact H.keep.held.words4.eval.2), trivial⟩
    · trivial
  · rcases List.mem_append.mp hp' with hp' | hp'
    · simp only [evA, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> exact align32 he (by decide) (by decide)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp'
      exact zI_lt (w := zW (2448 + 72 * q)) hv (Nat.le_refl _) (List.mem_range.mp hj)
  obtain rfl := List.mem_singleton.mp hT
  have H1 : PassedCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb s1.data := H.toPassedCut.eff (walk_eff he H.pt.run L1 hKb fun _ h ↦ no h) (by show offR _ ((0, 16) :: ((if q = 0 then [(112, 120)] else []) ++ [(11472, 11544)])) = true; split <;> decide) p1
  obtain ⟨e, z0, z1, z2, he'⟩ := zS_val (w := zW (2448 + 72 * q)) (q := 1) hv (Nat.le_refl _) hev 72 (Nat.le_refl _)
  have he' : e = valP a i x ch tw padsW q := he'
  rw [he'] at z0 z1 z2
  obtain ⟨S1, hm, hl⟩ := W.raw
  simp only [toEv, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hl
  obtain ⟨⟨l0, l1⟩, l2⟩ := hl
  have mr : ∀ {p : Reg64 × Sym}, p ∈ (if q = 7 then [] else evK (q + 1)) → p ∈ (toEv q).regs := fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)
  refine .done _ ⟨⟨H1, fun _ h7 ↦ ⟨?_, ?_⟩, fun h1 h7 ↦ ?_, fun p hp' ↦ ?_, fun p hp' h0 ↦ ?_, fun _ ↦ ?_⟩, W.stop⟩
  · refine (W.regs (.rdx, .ptr 1 16) (mr ?_)).trans ?_
    · rw [ite_eq_right (by omega)]; unfold evK; rw [ite_eq_right (by omega)]; exact List.mem_append_left _ (by simp)
    · show env.base 1 + BitVec.ofInt 64 16 = _
      rw [hb1]; rfl
  · exact W.regs (.rsi, .lit 442368) (mr (by rw [ite_eq_right (by omega)]; unfold evK; rw [ite_eq_right (by omega)]; exact List.mem_append_left _ (by simp)))
  · refine (W.regs (.rax, .ptr 0 2520) (mr ?_)).trans ((ev_ptr0 (c := a.call rt S m0) 2520).trans (lf_eq (a.call rt S m0) 2504).symm)
    rw [ite_eq_right (by omega)]; unfold evK; rw [ite_eq_right (by omega)]
    exact List.mem_append_right _ (by rw [ite_eq_right (by omega)]; simp)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hp' with h1 | rfl
    · obtain ⟨k0, k1⟩ := l2 p h1
      obtain ⟨o0, o1⟩ := H.lows p h1
      exact ⟨lane_eq hm (by decide) k0 o0, lane_eq hm (by decide) k1 o1⟩
    · exact ⟨lane_eq hm (by decide) l0 z0, lane_eq hm (by decide) l1 z1⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hp' with h1 | rfl
    · refine (W.regs (evR p, .reg (evR p)) (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, ?_, rfl⟩, rfl⟩))).trans (H.highs p h1 h0)
      rw [List.tail_range]; exact List.mem_range'_1.mpr ⟨h0, by omega⟩
    · exact (W.regs (evR p, zS 1 (zW (2448 + 72 * p)) 2 72) (List.mem_append_left _ (List.mem_append_right _ (by rw [ite_eq_right (by omega)]; exact List.mem_singleton_self _)))).trans z2
  · by_cases h0 : q = 0
    · subst h0
      exact fw_of (c := a.call rt S m0) (o := 96) (W.wordS (r := 0) (o := 112) (v := zS 1 (zW 2448) 2 72) (List.mem_singleton_self _) rfl z2)
    · refine fwSame ((walk_eff he H.pt.run L1 hKb fun _ h ↦ no h).fr (R := [(96, 104)]) ?_) (by decide) (H.high0 (by omega))
      show offR _ ((0, 16) :: ((if q = 0 then [(112, 120)] else []) ++ [(11472, 11544)])) = true
      rw [ite_eq_right h0]; decide

/-- **The eight sums.** -/
theorem PassedCut.evals (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (H : PassedCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb st.data) (hpc : st.pc = Host.addrOf (k + 7538)) :
    Eventually (step1 Host.exe) (fun st' ↦ Evd rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb 8 st'.data ∧ st'.pc = Host.addrOf (k + 7776)) st := by
  have all : ∀ q ≤ 8, Eventually (step1 Host.exe) (fun st' ↦ Evd rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb q st'.data ∧ st'.pc = Host.addrOf (k + evP q)) st := by
    intro q
    induction q with
    | zero => exact fun _ ↦ .done _ ⟨⟨H, fun h ↦ absurd h (Nat.lt_irrefl 0), fun h ↦ absurd h (by decide), fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _), fun h ↦ absurd h (Nat.lt_irrefl 0)⟩, hpc⟩
    | succ q ih => exact fun hq ↦ (ih (by omega)).bind fun s1 ⟨h1, h2⟩ ↦ h1.step hp he hq h2
  exact all 8 (Nat.le_refl _)

end

end

#guard_axioms PassedCut.evals

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
