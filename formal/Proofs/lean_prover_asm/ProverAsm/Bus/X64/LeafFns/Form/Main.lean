module

public import ProverAsm.Bus.X64.LeafFns.Form.Sum
public import ProverAsm.Bus.X64.LeafFns.Post
import ProverAsm.Bus.X64.LayoutOf.Tail.End.Callees
import ProverAsm.Contract.Prove.ImageTransform
import ProverAsm.Heavy

/-!
# `leaf::accumulate_form` meets its contract

- `step`: a call, by the contract of the calls on lower coordinates; `rec_all`: each height;
- `form_to`: the contract `AccumulatePost`, the hole left alone, or a stop of `grow_one`;
- `form_abort`: `AccumulateAbort` from the code of the three functions and the contracts of `malloc` and `realloc`. No check of the Rust fails.
-/

namespace ProverAsm.Bus.X64.LeafFns.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff SpecTo GrowTo vblk inRegions_append)
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Balance (Coord BusForm accumulateForm)
open ProverX64V3Clmul.Bus.LeafAccumulateForm

set_option linter.unusedSectionVars false

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc Sf k : Nat} {σ : RtState} {m : MachineData} {r0 : List Blk}
  {c : Coord} {w : E} {base : Nat} {f : BusForm} {h : Hd} {pp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

theorem tag_fit {n : Nat} (hc : CoordFit base n c) : Tg (tagC c) := by
  cases c with
  | const _ => exact .inl rfl
  | col _ => exact .inr (.inl rfl)
  | scaled _ _ => exact .inr (.inr (.inl rfl))
  | prod _ _ _ => exact .inr (.inr (.inr (.inl rfl)))
  | sum _ => exact .inr (.inr (.inr (.inr rfl)))
  | index => exact hc.elim
  | publicCol _ => exact hc.elim

/-- **Each arm** to the function's end. -/
theorem arms (hpre : AccumulatePre rt S σ c w base f pp cap inputs m) (F : Fy (pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) inputs)
    (hsz : f.coeffs.size = h.n) (hgr : GrowTo Stp rt Sc) (hSc : Sc + 80 ≤ Sf) (hrec : Rec Stp rt S (coordHeight c)) (hSf : S + 80 * coordHeight c ≤ Sf)
    (hfit : AccumulateFit (reg m .rdi) base c f) (hp : Placed code k)
    (hA : AtO (pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (arm (tagC c)) (blF h) (HdF h pp cap f) g st) :
    Eventually (step1 Host.exe) (Done Stp rt Sf σ m h pp cap (accumulateForm base c w f)) st := by
  have hw := hpre.2.2.2.2.1
  have hbase := hpre.2.2.2.2.2.1
  have hc : Balance.CoordAt st.data.dmem (reg m .rdi) c := by
    obtain ⟨-, σ1, H⟩ := hA.p
    exact coord_now F hpre.2.2.2.1 H
  have hcf := hfit.2.1
  cases c with
  | const v => exact const_arm F hw hp hc hA
  | col i =>
    have hcf : base ≤ i ∧ i < base + f.coeffs.size := hcf
    exact col_arm F hw hp hbase hc hcf.1 (hsz ▸ hcf.2) hA
  | scaled i v =>
    have hcf : base ≤ i ∧ i < base + f.coeffs.size := hcf
    exact scaled_arm F hw hp hbase hc hcf.1 (hsz ▸ hcf.2) hA
  | prod i j v =>
    have hcf : base ≤ i ∧ base ≤ j := hcf
    have h51 : f.prods.length + 1 ≤ 2 ^ 51 := hfit.2.2
    exact prod_arm F hw hp hgr hSc hbase hc hcf.1 hcf.2 (by omega) hA
  | sum cs => exact sum_arm hpre F hrec hSf hfit hp hA
  | index => exact hcf.elim
  | publicCol _ => exact hcf.elim

/-- **A call**, by the contract of the calls on lower coordinates. -/
theorem step (hp : Placed code k) (hgr : GrowTo Stp rt Sc) (hSc : Sc + 80 ≤ S) (hrec : Rec Stp rt S (coordHeight c)) (hfit : AccumulateFit (reg m .rdi) base c f)
    (hpre : AccumulatePre rt S σ c w base f pp cap inputs m) : ∃ h r0, FormAt m.dmem (reg m .rcx) h pp cap f ∧
      (pa rt (S + 80 * coordHeight c) σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0).Ok ∧
      Eventually (step1 Host.exe) (Done Stp rt (S + 80 * coordHeight c) σ m h pp cap (accumulateForm base c w f)) ⟨m, Kraken.label! accumulateFormLabel⟩ := by
  obtain ⟨h, r0, hF, F⟩ := fy hpre (by omega)
  refine ⟨h, r0, hF, F.ok, ?_⟩
  rw [show Kraken.label! accumulateFormLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have hA := start (k := k) hpre hfit.1 hF F
  have hjt := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact Eventually.bind (jump hp F.ok (tag_fit hfit.2.1) hF hjt hA) fun st1 ⟨g, hB⟩ ↦ arms hpre F hF.hd.size hgr (by omega) hrec (Nat.le_refl _) hfit hp hB

/-- Two headers of one form are the same. -/
theorem hd_eq {d : DataMem} {a : BitVec 64} {h h' : Hd} {cap cap' : Nat} {pp pp' : BitVec 64} {f f' : BusForm} (F : FormAt d a h pp cap f) (F' : FormAt d a h' pp' cap' f') : h = h' := by
  obtain ⟨cc, cp, n⟩ := h
  obtain ⟨cc', cp', n'⟩ := h'
  have e0 : cc = cc' := Push.usize_unique' F.w0 F'.w0
  have e1 : cp = cp' := BitVec.eq_of_toNat_eq (Push.usize_unique' F.w1 F'.w1)
  have e2 : n = n' := Push.usize_unique' F.w2 F'.w2
  rw [e0, e1, e2]

/-- **The calls of each height.** -/
theorem rec_all (hp : Placed code k) (hgr : GrowTo Stp rt Sc) (hSc : Sc + 80 ≤ S) : ∀ n, Rec Stp rt S n
  | 0 => fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | n + 1 => fun c hc w base f pp cap inputs σ m hpre hfit h hF ↦ by
    obtain ⟨h', r0, hF', -, hE⟩ := step hp hgr hSc (fun c' hc' ↦ rec_all hp hgr hSc n c' (by omega)) hfit hpre
    obtain rfl := hd_eq hF hF'
    exact hE

/-- **`accumulate_form` meets its contract**, its stops in `Stp`. -/
theorem form_to (hp : Placed code k) (hgr : GrowTo Stp rt Sc) (hSc : Sc + 80 ≤ S) :
    SpecTo Stp (Kraken.label! accumulateFormLabel) (fun m ↦ AccumulatePre rt S σ c w base f pp cap inputs m ∧ AccumulateFit (reg m .rdi) base c f)
      fun m m' ↦ AccumulatePost rt S σ c w base f pp cap m m' ∧ HoleKept m m' := fun m ⟨hpre, hfit⟩ ↦ by
  obtain ⟨h, r0, hF, C, hE⟩ := step hp hgr hSc (rec_all hp hgr hSc _) hfit hpre
  refine hE.mono fun st hs ↦ hs.imp_left fun ⟨h1, h2, σ2, came, E, pp', cap', hcm, hF', hsm⟩ ↦ ⟨h1, h2, ?_, E.hole⟩
  subst hcm
  have hcw := hF.cp_word
  have hsz := hF.hd.size
  have hpw : (vblk pp' 40 cap' ++ vblk h.cp 24 h.n).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    obtain ⟨r, -, hl⟩ := E.live
    exact (List.pairwise_append.mp ((hl.pairwise_iff fun h ↦ by unfold Apart at h ⊢; omega).mp E.frame.2.2.1.2.1)).1
  have hcf : ∀ a, InRange h.cp (24 * h.n) a → InRegions (vblk h.cp 24 h.n) a := fun a ha ↦ Push.buf_mem ha
  have hla := E.frame.2.2.1
  have cfb : ∀ a, InRegions (vblk h.cp 24 h.n) a → (st.data.dmem.get? a).isSome ∧ ¬ σ2.own a := fun a ⟨b, hb, ha⟩ ↦ by
    have hm := Eff.mem E (List.mem_append_right _ hb)
    obtain ⟨i, hi, rfl⟩ := range_offset ha
    exact ⟨(hla.2.2 b hm).1 i hi, hla.1 b hm i hi⟩
  obtain ⟨⟨r1, r2⟩, r3, r4, r5, r6, r7, r8⟩ := Eff.relPost E (W' := fun p ↦ InRange (reg m .rcx) 72 p ∨ InRegions (vblk pp 40 cap) p ∨ InRange h.cp (24 * h.n) p) fun p hp ↦ by
    rcases hp with ⟨b, hb, ha⟩ | hp
    · obtain rfl := List.mem_singleton.mp hb
      exact .inl ha
    · exact .inr ((inRegions_append.mp hp).imp_right Push.mem_buf)
  unfold AccumulatePost
  rw [hcw, hsz]
  refine ⟨σ2, pp', cap', ⟨⟨r1, fun p hn hs ↦ ?_⟩, r3, r4, r5, r6, r7, r8⟩, E.df, ?_, fun b hb ↦ Eff.blocksLive E b (List.mem_append_left _ hb), ?_, ?_, hF'.bus,
    fun i hi ↦ hF.head hF' hi, hF'.w4, hF'.w3, hF'.buf.lt, fun e ↦ (hsm e).1⟩
  · by_cases hc : InRegions (vblk h.cp 24 h.n) p
    · exact (cfb p hc).1
    · exact r2 p (fun h ↦ hn (h.imp_right fun h ↦ (inRegions_append.mp h).resolve_right hc)) hs
  · obtain ⟨r, hl, hl'⟩ := E.live
    rw [List.append_assoc] at hl hl'
    exact hl'.trans ((perm_erase hl).append_left _)
  · refine .inr fun b hb ↦ ?_
    have hm := Eff.moved (z := pa rt (S + 80 * coordHeight c) σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) C E
    have hbl := Eff.blocksLive E b (List.mem_append_left _ hb)
    refine ⟨hbl.2.1, hbl.2.2, fun i hi ↦ ?_⟩
    have hx : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := ProverAsm.Contract.Prove.EntryImage.inRange_base hi
    have hsrc := E.new b (List.mem_append_left _ hb) _ hx
    refine ⟨hsrc.imp_right fun h ↦ h.imp_right fun h ↦ (inRegions_append.mp h).resolve_right fun ⟨b', hb', hx'⟩ ↦ ?_, hla.1 b (Eff.mem E (List.mem_append_left _ hb)) i hi,
      fun hs ↦ (C.stack_byte hs).2.1 hsrc⟩
    exact ProverAsm.Bus.X64.LayoutOf.Body.apart_no_byte hbl.2.2 (Eff.blocksLive E b' (List.mem_append_right _ hb')).2.2 ((List.pairwise_append.mp hpw).2.2 b hb b' hb') hx hx'
  · intro p ⟨b, hb, ha⟩ ho
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (C.wl p ⟨_, .head _, ha⟩).2.1 (E.frame.2.2.2.2.1 p ho)
    · obtain rfl := List.mem_singleton.mp hb
      exact (cfb p (hcf p ha)).2 ho

/-- **`AccumulateAbort` from the code.** -/
theorem form_abort {kg kf Sr : Nat} (hp : Placed code k) (hpg : Placed ProverX64V3Clmul.Bus.LeafBlockGrowOne.code kg)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 208 ≤ S) : AccumulateAbort rt S :=
  fun _ _ _ _ _ _ _ _ ↦ form_to (Stp := ProverX64V3Clmul.Runtime.AllocAbort) (Sc := Sr + 128) hp
    (ProverAsm.Bus.X64.LayoutOf.Tail.End.growTo hpg hpf hmal hre (Nat.le_refl _) fun _ h ↦ h) (by omega)

end

#guard_axioms form_to
#guard_axioms form_abort

end ProverAsm.Bus.X64.LeafFns.Form
