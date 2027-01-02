module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.Job
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Dispatch
import ProverAsm.Heavy

/-!
# `open`'s dispatch of the slices, from its head to its end (x86-64)

- `SlotVecs`: what the workers' slots hold: no vector, or a vector with its bytes; `SlotVecs.blocks`: the vectors' blocks;
- `SliceEnd`: the state at the dispatch's end (directive 2235): the vectors add up to the model's slices;
- `SliceHead.dispatch`: from the head to the end, or to a refused allocation of a claim.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.KeccakGkr.Stage (StepState)
open ProverX64V3Clmul.Mle.MleEval (bytesVal)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.RowsSums (workerId)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (TaskEnv JobIn slotOf lits rodMasks)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.SlotSlices (sliceCalls slotK slotW SlotVec valE accOf slots_total)

set_option Elab.async false

@[expose] public section

/-- **What slot `w` holds**: no vector (`v w = none`), or a vector at `p` with the bytes `a w`. -/
def SlotIs (sl : BitVec 64) (v : Nat → Option (BitVec 64)) (a : Nat → Nat → UInt8) (d : DataMem) (w : Nat) : Prop :=
  (v w = none ∧ WordAt d (slotOf sl w + BitVec.ofNat 64 0) 8 (2 ^ 64 - 1) ∧ a w = fun _ ↦ 0) ∨ ∃ p, v w = some p ∧ SlotVec (slotOf sl w) 64 d p (a w)

/-- The vector of slot `w`, as its words say. -/
def vecAt (sl : BitVec 64) (d : DataMem) (w : Nat) : Option (BitVec 64) :=
  if wordOf d (slotOf sl w + BitVec.ofNat 64 0) 8 = 2 ^ 64 - 1 then none else some (BitVec.ofNat 64 (wordOf d (slotOf sl w + BitVec.ofNat 64 8) 8))

/-- The vectors' blocks from slot `i` on, `n` slots. -/
def vecsB (v : Nat → Option (BitVec 64)) : Nat → Nat → List Region
  | _, 0 => []
  | i, n + 1 => ((v i).map fun p ↦ (p, 196608)).toList ++ vecsB v (i + 1) n

/-- **At the end of the dispatch of the slices** (directive 2235). The slots' vectors, `v` and `a`, add up to the model's slices. -/
structure SliceEnd [Kraken.Labels] (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP ptP : BitVec 64) (Q : TabPtrs) (x : StepState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (sl : BitVec 64) (v : Nat → Option (BitVec 64)) (a : Nat → Nat → UInt8)
    (m : MachineData) : Prop where
  body : Body c lines (vecsB v 0 c.X.T ++ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) sp pf pv σc m
  rbx : reg m .rbx = BitVec.ofNat 64 (128 * c.X.T)
  r15 : reg m .r15 = BitVec.ofNat 64 c.X.T
  kept : StepsKept c inP ptP x m
  tabs : TabsKept c Q x.rs m
  own : FW c m 8 sl.toNat ∧ FW c m 112 c.X.T
  caps : FW c m 704 (c.of 816).toNat ∧ FW c m 816 (c.of 808).toNat
  slots : ∀ w < c.X.T, SlotIs sl v a m.dmem w
  sum : ∀ j < 4096, ((List.range c.X.T).map fun w ↦ valE (a w) j).sum = (ProverAsm.Model.KeccakGkr.slotSlices c.shape c.col x.rs).getD j 0

end

public section

/-- A slot after its claims, as its words say. -/
theorem slotK_is {sl : BitVec 64} {δ : Nat → Nat → UInt8} {a : Nat → Nat → UInt8} {w : Nat} {ks : List Claim} {d : DataMem} (ha : a w = accOf δ ks) (h : (slotK sl 64 δ).I w ks d) : SlotIs sl (vecAt sl d) a d w := by
  unfold slotK at h
  dsimp only at h
  refine h.elim (fun ⟨e, h⟩ ↦ ?_) fun ⟨_, p, h⟩ ↦ ?_
  · have hv : vecAt sl d w = none := ite_eq_left h.2
    exact .inl ⟨hv, h, by rw [ha, e]; rfl⟩
  · have hv : vecAt sl d w = some p := by
      unfold vecAt
      have h1 : ¬wordOf d (slotOf sl w + BitVec.ofNat 64 0) 8 = 2 ^ 64 - 1 := by rw [h.cap.2]; exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (m := 100) (Nat.le_of_ble_eq_true rfl) (by decide))
      rw [ite_eq_right h1, h.ptr.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact .inr ⟨p, hv, by rw [ha]; exact h⟩

theorem slotK_blocks {sl : BitVec 64} {δ : Nat → Nat → UInt8} {w : Nat} {d : DataMem} : (slotK sl 64 δ).H w d = ((vecAt sl d w).map fun p ↦ (p, 196608)).toList := by
  unfold slotK vecAt
  dsimp only
  split <;> rfl

/-- The blocks of the slots, one slot after the other. -/
theorem vecsB_eq {W : Nat → List Region} {v : Nat → Option (BitVec 64)} : ∀ (n i : Nat), (∀ w, i ≤ w → w < i + n → W w = ((v w).map fun p ↦ (p, 196608)).toList) → (List.range' i n).flatMap W = vecsB v i n
  | 0, _, _ => rfl
  | n + 1, i, h => by
    rw [List.range'_succ, List.flatMap_cons, vecsB, h i (Nat.le_refl _) (by omega), vecsB_eq n (i + 1) fun w h1 h2 ↦ h w (by omega) (by omega)]

section
variable [Host] {k k1 S : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState} {inP ptP sl : BitVec 64} {Q : TabPtrs} {x : StepState}

/-- **The site's conditions at the head.** -/
theorem SliceHead.at (he : OEntry c) (F : SliceFile c) (H : SliceHead c lines inP ptP Q x sp pf pv σ sl st.data) (hpc : st.pc = Host.addrOf (k + 2099)) : AtHeadK sliceK k c.dc σ lines (sliceN c) st := by
  have R := H.body.run
  have hP := he.facts.steps
  have hn58 := point_lt he
  have hn64 : c.n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hnk : c.n >>> 8 < 2 ^ 51 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) hn58
  have l : (Sym.load 0 560 8).eval (sliceK.headEnv c.dc st.data) = BitVec.ofNat 64 c.n := ProverX64V3Clmul.Trace.eval_load (env := sliceK.headEnv c.dc st.data) (r := 0) H.steps.at
  exact
    { pc := hpc
      rsp := H.body.rsp.trans (of_eq c 0)
      it := H.r12
      cnt := by
        show BinOp.apply .shl .W64 (BinOp.apply .shr .W64 ((Sym.load 0 560 8).eval _) (BitVec.ofNat 64 8)) (reg st.data .r13) = _
        rw [l, H.r13, ProverX64V3Clmul.Trace.shr_apply hn64 8 (by decide), show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ProverX64V3Clmul.Trace.shl_apply _ 6 (by decide)]
        exact congrArg (BitVec.ofNat 64) (by show 2 ^ 6 * (c.n / 2 ^ 8) = (c.n >>> 8) * 64; rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm]; rfl)
      nLt := by show (c.n >>> 8) * 64 < 2 ^ 64; omega
      inv := R.headInv (sliceFit F) he F.free
      df := H.body.df
      regs := fun p hp ↦ absurd hp List.not_mem_nil
      itW := .inr (.inr (.inl H.it.at))
      zt := .inl rfl
      nt := fun b hb ↦ by cases hb }

/-- **The dispatch of the slices.** -/
theorem SliceHead.dispatch (hp : Placed openCode k) (h1 : Placed ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1.code k1) (he : OEntry c) (F : SliceFile c) (L : SiteLib c S) (hS : 5376 + 8 + c.rt.budget ≤ S) (hrl : x.rs.length = c.nv)
    (H : SliceHead c lines inP ptP Q x sp pf pv σ sl st.data) (hpc : st.pc = Host.addrOf (k + 2099)) :
    Eventually (step1 Host.exe) (fun s ↦ ClaimNull (sliceCalls k1) s ∨ s.pc = Host.addrOf (k + 2235) ∧ (∃ lines' σ' v a, SliceEnd c lines' inP ptP Q x sp pf pv σ' sl v a s.data) ∧ Stay c (c.baseB inP ptP) (siteDr sliceK) st.data.dmem s.data.dmem) st := by
  have R := H.body.run
  have J := slice_job (S := S) he F h1 hS hrl H
  refine (job_run sliceKit hp he (sliceFit F) L R (H.at he F hpc) J).mono fun s hs ↦ hs.imp_right fun ⟨σ', lines', cs, D⟩ ↦ ?_
  have mem0 : (sl, 128 * c.X.T) ∈ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q := List.mem_cons_self ..
  have hBf : ∀ q, sliceBf c sl q → Ours c ((sl, 128 * c.X.T) :: tabsBl c inP ptP Q) q := fun q hq ↦ .inr ⟨_, mem0, hq⟩
  -- What each slot holds.
  have hI := D.slots.after
  let a : Nat → Nat → UInt8 := fun w ↦ accOf (sliceEnv c Q x.rs).delta (cs.filter (·.worker == w))
  have hslots : ∀ w < c.X.T, SlotIs sl (vecAt sl s.data.dmem) a s.data.dmem w := fun w hw ↦ slotK_is rfl (hI w hw)
  obtain ⟨R', K⟩ := D.run he (sliceFit F) F.free R (H.body.rsp.trans (of_eq c 0)) H.body.df hBf fun w _ ↦ by
    rw [slotK_blocks]
    cases vecAt sl s.data.dmem w with
    | none => exact ⟨fun _ h ↦ absurd h List.not_mem_nil, .nil⟩
    | some p => exact ⟨fun b hb ↦ by rw [List.mem_singleton.mp hb]; exact (by decide : 0 < 196608), List.pairwise_singleton ..⟩
  have hsl : slotsB (sliceSl c Q sl x.rs) c.X.T s.data.dmem = vecsB (vecAt sl s.data.dmem) 0 c.X.T := by
    unfold slotsB
    rw [List.range_eq_range']
    exact vecsB_eq _ _ fun w _ _ ↦ slotK_blocks
  rw [hsl] at R'
  have hsh : ∀ q, LineB c lines q ∨ c.X.W lines st.data.dmem q → c.X.Shared lines st.data.dmem q := fun q hq ↦ hq.elim (fun hq ↦ .inl (.inr (.inr hq))) fun hq ↦ .inl hq
  have hap := (List.pairwise_cons.mp R.blApart).1
  have inB : ∀ b ∈ tabsBl c inP ptP Q, b ∈ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q := fun b hb ↦ List.mem_cons_of_mem _ hb
  have Y : Stay c (tabsBl c inP ptP Q) (siteDr sliceK) st.data.dmem s.data.dmem := stay_of he R K (fun _ h ↦ h) inB fun b hb q hq ↦ by
    have ho := (R.blOff b (inB b hb) q hq).1
    exact ⟨fun h ↦ ho (hsh q (.inl h)), fun h ↦ h.elim (fun h ↦ ho (hsh q (.inr h))) fun h ↦
      ProverX64V3Clmul.Runtime.not_inRange_of_apart (hap b hb) (R.block_reg he mem0).2.2.1 (R.block_reg he (inB b hb)).2.2.1 hq h⟩
  have hsv := saved_keep he R H.body.saved K fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact fun h ↦ R.stackX q (.inl h) (hsh q (.inl hq))
    · exact fun h ↦ R.stackX q (.inl h) (hsh q (.inr hq))
    · exact ours_stk he R (hBf q hq)
  have hb : ∀ b ∈ c.baseB inP ptP, b ∈ tabsBl c inP ptP Q := fun _ h ↦ List.mem_append_right _ h
  refine ⟨D.pc, ⟨lines', σ', vecAt sl s.data.dmem, a, ?_⟩, Y.fit hb (by decide)⟩
  have hM := slice_model (Q := Q) he x.rs
  have hti : ProverAsm.Runtime.Tiles c.X.T 0 ((c.shape.n >>> 8) * 2 ^ c.shape.slotLog) cs := by rw [shape_slotLog, shape_n]; exact D.slots.tiles
  exact
    { body := ⟨D.site.rsp.trans (of_eq c 0).symm, D.site.df, hsv, R'⟩
      rbx := (D.regs (.rbx, .kept .rbx) (by simp [sliceK])).trans H.rbx
      r15 := (D.regs (.r15, .kept .r15) (by simp [sliceK])).trans H.r15
      kept := H.kept.keep hrl Y hb (by decide)
      tabs := H.tabs.keep Y (fun _ h ↦ List.mem_append_left _ h) (by decide)
      own := ⟨Y.fw (by decide) H.own.1, Y.fw (by decide) H.own.2⟩
      caps := ⟨Y.fw (by decide) H.caps.1, Y.fw (by decide) H.caps.2.1⟩
      slots := hslots
      sum := fun j hj ↦ slots_total hM (by rw [hrl]; show 8 ≤ c.P + 4; have := he.facts.steps; omega) hti (by rw [shape_slotLog]; exact hj) }

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.SliceHead.dispatch
