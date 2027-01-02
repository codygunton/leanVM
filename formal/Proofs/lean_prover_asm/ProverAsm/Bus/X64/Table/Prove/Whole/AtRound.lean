module

public import ProverAsm.Bus.X64.Table.Prove.CutState
public import ProverAsm.Bus.X64.Table.Prove.Step
import ProverAsm.Bus.X64.Table.Prove.Driver
import ProverAsm.Bus.X64.Table.Prove.Form.Input
import ProverAsm.Bus.X64.Table.Prove.Sizes
import ProverAsm.Mle.Eq
import ProverAsm.Heavy

/-!
# What C8.09 says of the cuts

`round_row`, `final_row`: the cut at the head of the loop over the rounds (1303) and the one after the last round (5066) have what the row names: the transcript, the point's buffer, the weights, the inputs.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode TableRounds)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

public section
variable [Host] {c : TCall} {r : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {m : MachineData}

omit [Host] in
/-- **A table's input** in a memory that has its bytes. -/
theorem input_keep {d d' : DataMem} {p : BitVec 64} {b : TableInputBufs} {t : TableInputData} (h : TableInputAt d p b t) (hp : Same d d' p tableInputBytes) (hr : ∀ x ∈ b.regions t, Same d d' x.1 x.2) : TableInputAt d' p b t := by
  have z : ∀ a : BitVec 64, off a 0 = a := fun a ↦ BitVec.add_zero a
  have vec : ∀ {o : Nat} {q : BitVec 64} {n : Nat}, o + 24 ≤ tableInputBytes → VecAt d (off p o) q n → VecAt d' (off p o) q n := fun {o q n} ho h ↦ by
    obtain ⟨cap, h1, h2, h3, h4⟩ := h
    have s := hp.part o 24 ho
    exact ⟨cap, usize_keep h1 (s.head (by decide)), usize_keep h2 (s.part 8 8 (by decide)), usize_keep h3 (s.part 16 8 (by decide)), h4⟩
  have row : ∀ {a : BitVec 64} {k n i o w : Nat}, Same d d' a (k * n) → i < n → o + w ≤ k → Same d d' (off a (k * i + o)) w := fun {a k n i o w} h hi ho ↦ by
    have h1 : k * i + k ≤ k * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    exact h.part (k * i + o) w (by omega)
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, ⟨h6, h7, h8, h9, h10⟩, h11⟩ := h
  refine ⟨⟨by have := vec (o := 0) (by decide) (by rw [z]; exact h1); rwa [z] at this, es_keep h2 (hr _ (.head _))⟩, ⟨vec (by decide) h3, h4.1, fun i hi ↦ ?_⟩, h5.keep (hp.part 48 24 (by decide)),
    ⟨usize_keep h6 (hp.part 72 8 (by decide)), usize_keep h7 (hp.part 80 8 (by decide)), h8, h9, h10.1, h10.2.1, fun i hi ↦ ?_⟩, usize_keep h11 (hp.part 88 8 (by decide))⟩
  · obtain ⟨a1, a2, a3⟩ := h4.2 i hi
    have s := hr (b.prods, 40 * t.prods.length) (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_singleton_self _, decide_eq_true (by simp only; omega)⟩)))
    exact ⟨usize_keep a1 (row (o := 0) (w := 8) s hi (by decide)), usize_keep a2 (row s hi (by decide)), a3.keep (row s hi (by show 16 + 24 ≤ 40; decide))⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h10.2.2 i hi
    have s := hr (b.slice, 16 * t.cols.length) (List.mem_cons_of_mem _ (List.mem_append_right _ (.head _)))
    refine ⟨usize_keep a1 (row (o := 0) (w := 8) s hi (by decide)), usize_keep a2 (row s hi (by decide)), a3, a4, a5.1, a5.2.keep ?_⟩
    have hc : i < b.cols.length := by have := h10.2.1; omega
    have hz : i < (b.cols.zip t.cols).length := by rw [List.length_zip]; omega
    have := hr (b.cols[i], 8 * t.cols[i].length) (List.mem_cons_of_mem _ (List.mem_append_right _ (.tail _ (List.mem_map.mpr ⟨(b.cols[i], t.cols[i]), by rw [← List.getElem_zip (h := hz)]; exact List.getElem_mem _, rfl⟩))))
    rw [← flat_len K.toBytes 8 (fun _ ↦ rfl), List.getD_eq_getElem _ _ hc]
    exact this

/-- **The six inputs** at a state of the body are as they were. -/
theorem inputs_now (he : Entry c) (H : HomeC c) {f : Nat} {own : List (BitVec 64 × Nat)} (hk : KeptC c f σ' lines own m) : ∀ i < 6, TableInputAt m.dmem (off (reg c.m0 .rsi) (tableInputBytes * i)) (c.a.bufs.getD i default) (c.a.ts.getD i default) := fun i hi ↦ by
  have hb : c.a.bufs.length = 6 := he.pre.2.2.2.2.2.2.1
  have ht : c.a.ts.length = 6 := he.pre.2.2.2.2.2.1
  have same : ∀ {x : BitVec 64 × Nat}, x ∈ inputs c → Same c.m0.dmem m.dmem x.1 x.2 := fun {x} hx ↦ Same.of_range fun q hq ↦ (he.ro_seen H hk (List.mem_append_left _ hx) (Nat.lt_of_le_of_lt (Nat.zero_le _) hq)).2 q hq
  refine input_keep (he.pre.2.2.2.2.2.2.2.1 i hi) ((same (x := (reg c.m0 .rsi, 6 * tableInputBytes)) (.head _)).part _ _ (by simp only [tableInputBytes]; omega)) fun x hx ↦ same ?_
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(c.a.bufs.getD i default, c.a.ts.getD i default), ?_, hx⟩)
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  have hz : i < (c.a.bufs.zip c.a.ts).length := by rw [List.length_zip]; omega
  rw [← List.getElem_zip (h := hz)]
  exact List.getElem_mem _

/-- The shared part. -/
theorem rounds_row (he : Entry c) (H : HomeC c) {bl : List (BitVec 64 × Nat)} (hr : r ≤ c.a.n) (hrun : transcriptRun (driverAt c.a r) c.a.ps.sponge = some (d, sp, bytes)) (hb : Body c σ' lines (P.blocks c.a.n ++ bl) sp bytes pv m)
    (hw : Words1 c P m) (hc : Statement.Bus.EsAt m.dmem P.chi d.chi) : TableRounds c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a c.m0 r m := by
  have h6 := he.pre.2.2.2.2.2.1
  obtain ⟨x, hx, hchi⟩ := driverAt_chi h6 (fun t ht ↦ (he.pre.2.2.2.2.2.2.2.2.1 t ht).2.2) (he.pre.2.2.2.2.2.2.2.2.2.2.2.2.1) hr hrun
  have hl : x.1.length = r := by
    have h1 := congrArg List.length hchi
    rw [(he.sizes hr hrun).2, List.length_append, List.length_replicate, List.length_reverse] at h1
    omega
  have k := hb.kept
  refine ⟨σ', lines, _, x, sp, bytes, P.chi, ⟨k.rsp, k.df, k.saved, k.ret, k.run, k.inTask, k.hole, k.mem, k.own⟩, hx, ⟨hb.ground, pv, hb.ps, fun _ h ↦ List.mem_append_right _ h⟩, hw.chi.1, ?_, ?_, inputs_now he H (hb.keptC H)⟩
  · rw [show ProverAsm.Bus.X64.Stages.chiOf c.a.n x.1 = d.chi by rw [hchi, ProverAsm.Bus.X64.Stages.chiOf, hl]]
    exact hc
  · rcases Nat.eq_zero_or_pos c.a.n with h0 | h0
    · exact .inl (by omega)
    · exact .inr ⟨(P.chi, 24 * c.a.n), List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨.tail _ (.head _), decide_eq_true (by simp only; omega)⟩))), rfl, le_rfl⟩

/-- **The head of the loop over the rounds.** -/
theorem round_row (he : Entry c) (H : HomeC c) (h : RoundCut c r σ' lines P d sp bytes pv m) : TableRounds c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a c.m0 r m ∧
    ∃ ptr, Statement.Bus.VecEAt m.dmem (tf c.m0 1280) ptr (eqTable (c.a.zeta.take (c.a.n - 1 - r))).toList := by
  refine ⟨rounds_row (bl := []) he H h.lt.le h.run (by rw [List.append_nil]; exact h.rounds.body) h.rounds.words1 h.rounds.chi, P.eqr.1, ?_⟩
  have e := driverAt_eqr he.pre.2.2.2.2.2.1 (fun t ht ↦ (he.pre.2.2.2.2.2.2.2.2.1 t ht).2.2) (he.pre.2.2.2.2.2.2.2.2.2.2.2.2.1) h.lt h.run
  obtain ⟨h1, h2, h3⟩ := h.rounds.eqr
  rw [show c.a.n - 1 - r = varAt c.a r from rfl, ← e]
  have hw := h.rounds.words1
  have hm : (P.eqr.1, 24 * P.eqr.2) ∈ P.blocks c.a.n ++ pv.block 1 := List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨.head _, decide_eq_true (by
    have h4 : 0 < d.eqr.size := by rw [e, ProverAsm.Mle.eqTable_size]; exact Nat.two_pow_pos _
    simp only; omega)⟩))
  obtain ⟨-, -, a1, a2, -, -⟩ := own_live (h.rounds.body.keptC H) hm
  simp only at a2
  have ef : ∀ o, off (tf c.m0 1280) o = tf c.m0 (1280 + o) := fun o ↦ (gf_add c.m0 1280 o).symm
  refine ⟨⟨P.eqr.2, ProverAsm.Bus.X64.usizeAt_of_wordAt hw.eqr.1 (by omega), ?_, ?_, ?_, by omega, a1, hw.align⟩, h3⟩
  · rw [ef]; exact ProverAsm.Bus.X64.usizeAt_of_wordAt hw.eqr.2 (BitVec.isLt _)
  · rw [ef, Array.length_toList]; exact ProverAsm.Bus.X64.usizeAt_of_wordAt h1 (by omega)
  · rw [Array.length_toList]; exact h2

/-- **After the last round.** -/
theorem final_row (he : Entry c) (H : HomeC c) (h : FinalCut c σ' lines P d sp bytes pv m) : TableRounds c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a c.m0 c.a.n m :=
  rounds_row he H le_rfl h.run h.finals.body h.finals.words1 h.finals.chi

end

#guard_axioms round_row
#guard_axioms final_row

end ProverAsm.Bus.X64.Table.Prove
