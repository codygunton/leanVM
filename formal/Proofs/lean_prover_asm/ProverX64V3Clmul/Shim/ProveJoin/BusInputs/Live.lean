import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Entry
import ProverAsm.Heavy

/-!
# The cut of the rows at the call of `prove_balance`

`Joined.live`: the words and the blocks that the code after the bus reads (`LiveWords`). `Joined.bus_call`: the cut `BusCall`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows ProverAsm.Bus.X64.BodyKit ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Model.Bus.Balance
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Commit.X64.Keep (dataBlocks)
open ProverX64V3Clmul.DropGlue (vecFree vecVecFree vecVecReads VecOk)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option maxRecDepth 2000

/-- The stretch is directives 3748 to 4853. -/
theorem bus_bounds : commitEnd = 3748 ∧ balanceCall = 4853 := by decide +kernel

section
variable [Host] {cd : Nat} {x : ProverAsm.Statement.Input} {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {W : Witness} {z : List E × E} {ps : ProverAsm.Model.Transcript.ProverState} {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own0 : List (BitVec 64 × Nat)} {t : PsArgs} {q : BitVec 64} {stack : List K} {bufs : DataBufs} {zb : BitVec 64}
  {columns layout : List (BitVec 64 × Nat)} {L : ProverAsm.Model.Layout.LayoutRs} {program bytes : BitVec 64} {st0 : MachineState} {pl po pi bP bQ bC : BitVec 64} {bo bi : Nat → BitVec 64} {sl sp q0 q1 q2 : BitVec 64} {σ1 : RtState} {own : List (BitVec 64 × Nat)} {st : MachineState}

variable (J : Joined cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx W z ps σ' T' pool' wp' sc' own0 t q stack bufs zb columns layout L program bytes st0 pl po pi bP bQ bC bo bi sl sp q0 q1 q2 σ1 own st)
include J

namespace Joined

/-- **The commitment, at the call.** -/
theorem commitment : CommitmentKept own T' x W z mx q stack bufs zb st.data ∧ dataBlocks bufs st.data.dmem (xf mx 2192) = dataBlocks bufs st0.data.dmem (xf mx 2192) :=
  commitment_keep J.from_.commitment (J.frame (by decide) (by decide)) (J.frame (by decide) (by decide)) fun _ hb _ ↦ J.old hb

omit J in
omit [Host] in
/-- The address of the slice of column `i`. -/
theorem buf {i : Nat} (hi : i < 210) : ((List.range 210).map fun i ↦ (sliceOf W q bo (outLen W) bi (inLen W) i).1).getD i 0 = (sliceOf W q bo (outLen W) bi (inLen W) i).1 := getD_range _ hi

theorem views : Views own W q (busArgs W (sliceOf W q bo (outLen W) bi (inLen W)) (Inp mx own t.heap.blocks bytes (8 * W.layout.bytecode.length)) t) := by
  obtain ⟨_, _, _, hW⟩ := J.honest
  have n := (honest_layout hW).2.2.2
  have l : ((List.range 210).map fun i ↦ (sliceOf W q bo (outLen W) bi (inLen W) i).1).length = 210 := by rw [List.length_map, List.length_range]
  refine ⟨l.trans n.symm, (colsL_length hW).trans n.symm, fun i hi ↦ ?_⟩
  have hi : i < 210 := l ▸ hi
  show match W.layout.placements.getD i none with
    | some p => ((List.range 210).map fun i ↦ (sliceOf W q bo (outLen W) bi (inLen W) i).1).getD i 0 = off q (8 * p.index)
    | none => Held own (((List.range 210).map fun i ↦ (sliceOf W q bo (outLen W) bi (inLen W) i).1).getD i 0) (8 * ((colsL W).getD i []).length)
  rw [buf hi]
  cases hp : W.layout.placements.getD i none with
  | some p => simp only; rw [slice_placed hW hi hp]
  | none =>
    simp only
    obtain ⟨h1, h2⟩ := (virtual_iff hW hi).mp hp
    have up : ∀ {b : BitVec 64} {n : Nat}, (∃ k, (b, k) ∈ columns ∧ n ≤ k) → Held own b n := fun ⟨k, hk, hn⟩ ↦ .inr ⟨_, (J.old (J.heap_old.2.1 _ (List.mem_append_left _ hk)).1).1, rfl, hn⟩
    by_cases h3 : i < 152
    · have h := (J.given.outAt (i - 116) (by omega)).2.2.2
      rw [show 116 + (i - 116) = i by omega] at h
      rw [slice_out h1 h3]
      exact up h
    · have h := (J.given.inAt (i - 152) (by omega)).2.2.2
      rw [show 152 + (i - 152) = i by omega] at h
      rw [slice_in (by omega) h2]
      exact up h

/-- **The blocks that the opening takes** are held since the cut, and are the same. -/
theorem later : (∀ c ∈ takenLater own t.heap bufs q zb mx st.data, c ∈ takenLater own0 t.heap bufs q zb mx st0.data ∧ c ∈ own0) ∧ (takenLater own t.heap bufs q zb mx st.data).Nodup := by
  have hd := J.commitment.2
  obtain ⟨-, -, h3, -⟩ := J.from_.held
  have hq : ∀ c ∈ own, c.1 = q ∨ c.1 = zb → c ∈ own0 := fun c hc h ↦ by
    have one : ∃ c' ∈ own0, c'.1 = c.1 := by
      rcases h with h | h
      · obtain ⟨c', h1, h2, -⟩ := J.stackBlock
        exact ⟨c', h1, h2.trans h.symm⟩
      · obtain ⟨c', h1, h2, -⟩ := J.from_.commitment.2.2.2.2.1.resolve_left (by have := point_pos J.from_.start; omega)
        exact ⟨c', h1, h2.trans h.symm⟩
    obtain ⟨c', h1, h2⟩ := one
    exact J.cut.addr (J.old h1).1 hc h2 ▸ h1
  have hf : ∀ c ∈ own.filter (fun c ↦ c.1 = q ∨ c.1 = zb), c ∈ own0.filter fun c ↦ c.1 = q ∨ c.1 = zb := fun c hc ↦ by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hc
    exact List.mem_filter.mpr ⟨hq c h1 (by simpa using h2), h2⟩
  unfold takenLater at h3 ⊢
  rw [hd]
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hc with hc | hc
    · refine ⟨List.mem_append_left _ hc, ?_⟩
      exact (List.mem_append.mp hc).elim (J.heap_old.1 c) (J.from_.commitment.2.2.2.2.2.1 c)
    · exact ⟨List.mem_append_right _ (hf c hc), (List.mem_filter.mp (hf c hc)).1⟩
  · obtain ⟨n1, -, n3⟩ := List.nodup_append.mp h3
    exact List.nodup_append.mpr ⟨n1, (own_nodup J.cut.start).filter _, fun a ha b hb ↦ n3 a ha b (hf b hb)⟩

set_option maxHeartbeats 1000000 in
/-- The two `Vec`s of virtual columns, with their blocks. -/
theorem live_columns : columns.map (·.1) = vecVecFree st.data.dmem (xf mx 1848) ++ vecVecFree st.data.dmem (xf mx 1872) ∧ VecOk st.data.dmem (xf mx 1848) ∧ VecOk st.data.dmem (xf mx 1872) ∧
    ∀ r ∈ vecVecReads st.data.dmem (xf mx 1848) ++ vecVecReads st.data.dmem (xf mx 1872), ∃ c ∈ columns, Shim.Drop.Within r.1 r.2 c.1 c.2 := by
  obtain ⟨g1, g2, g3, g4⟩ := J.from_.columnsAt
  have vv : ∀ o, clear runL o 24 = true → o + 24 ≤ 2888 → (∀ r ∈ vecVecReads st0.data.dmem (xf mx o), ∃ c ∈ columns, Shim.Drop.Within r.1 r.2 c.1 c.2) →
      vecVecFree st.data.dmem (xf mx o) = vecVecFree st0.data.dmem (xf mx o) ∧ vecVecReads st.data.dmem (xf mx o) = vecVecReads st0.data.dmem (xf mx o) ∧ (VecOk st0.data.dmem (xf mx o) → VecOk st.data.dmem (xf mx o)) := fun o h1 h2 hr ↦ by
    have hA : Shim.StartK.AgreeAt st0.data.dmem st.data.dmem (xf mx o) 24 := J.frame h1 h2
    have hR : ∀ r ∈ vecVecReads st0.data.dmem (xf mx o), Shim.StartK.AgreeAt st0.data.dmem st.data.dmem r.1 r.2 := fun r hr' i hi ↦ by
      obtain ⟨c, hc, hw1, hw2⟩ := hr r hr'
      have hco := J.heap_old.2.1 c (List.mem_append_left _ hc)
      have hcw := (own_live J.cut0.start hco.1).2.1
      unfold NoWrap at hcw
      refine (J.old hco.1).2 _ ((NativeRustcX64.Sym.inRange_iff hcw).mpr ?_)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
      omega
    obtain ⟨e1, e2⟩ := Shim.StartK.vecVecFree_congr hA hR
    refine ⟨e1, e2, fun hv ↦ ?_⟩
    unfold VecOk at hv ⊢
    rwa [hA.field (k := 2) (by omega), hA.field (k := 0) (by omega)]
  obtain ⟨v1, v2, v3⟩ := vv 1848 (by decide) (by decide) fun r hr ↦ g4 r (List.mem_append_left _ hr)
  obtain ⟨w1, w2, w3⟩ := vv 1872 (by decide) (by decide) fun r hr ↦ g4 r (List.mem_append_right _ hr)
  exact ⟨by rw [v1, w1]; exact g1, v3 g2, w3 g3, by rw [v2, w2]; exact g4⟩

/-- A virtual column's slice. -/
theorem virt_slice {i : Nat} (hi : i < 210) (hp : W.layout.placements.getD i none = none) :
    116 ≤ i ∧ i < 179 ∧ (sliceOf W q bo (outLen W) bi (inLen W) i).1 = ((List.range 36).map bo ++ (List.range 27).map bi).getD (i - 116) 0 ∧ ∃ n, ((sliceOf W q bo (outLen W) bi (inLen W) i).1, n) ∈ columns := by
  obtain ⟨_, _, _, hW⟩ := J.honest
  have hl : ((List.range 36).map bo).length = 36 := by rw [List.length_map, List.length_range]
  obtain ⟨h1, h2⟩ := (virtual_iff hW hi).mp hp
  refine ⟨h1, h2, ?_⟩
  by_cases h3 : i < 152
  · rw [slice_out h1 h3]
    refine ⟨?_, let ⟨n, hn, _⟩ := (J.given.outAt (i - 116) (by omega)).2.2.2; ⟨n, hn⟩⟩
    rw [List.getD_append _ _ _ _ (by omega)]
    exact (getD_range _ (by omega)).symm
  · rw [slice_in (by omega) h2]
    refine ⟨?_, let ⟨n, hn, _⟩ := (J.given.inAt (i - 152) (by omega)).2.2.2; ⟨n, hn⟩⟩
    rw [List.getD_append_right _ _ _ _ (by omega), hl, show i - 116 - 36 = i - 152 by omega]
    exact (getD_range _ (by omega)).symm

/-- A virtual column has a buffer of its own. -/
theorem live_virtual {i : Nat} (hi : i < 210) (hp : W.layout.placements.getD i none = none) : (∃ n, ((sliceOf W q bo (outLen W) bi (inLen W) i).1, n) ∈ columns) ∧
    ∀ j < i, W.layout.placements.getD j none = none → (sliceOf W q bo (outLen W) bi (inLen W) j).1 ≠ (sliceOf W q bo (outLen W) bi (inLen W) i).1 := by
  obtain ⟨b1, b2, b3, b4⟩ := J.virt_slice hi hp
  refine ⟨b4, fun j hj hpj ↦ ?_⟩
  obtain ⟨c1, c2, c3, -⟩ := J.virt_slice (i := j) (by omega) hpj
  rw [b3, c3]
  intro e
  have nd := J.given.apart
  have hl : ((List.range 36).map bo ++ (List.range 27).map bi).length = 63 := by rw [List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some] at e
  have := (List.Nodup.getElem_inj_iff nd).mp e
  omega

/-- The blocks that the frame names: each is held, each once, and the opening takes none of them. -/
theorem live_held : (∀ c ∈ (sp, 96) :: (sl, 3360) :: ([(q0, 1416), (q1, 1416), (q2, 1176)] ++ columns ++ layout), c ∈ own) ∧ ((sp, 96) :: (sl, 3360) :: ([(q0, 1416), (q1, 1416), (q2, 1176)] ++ columns ++ layout)).Nodup ∧
    (takenLater own t.heap bufs q zb mx st.data).Nodup ∧ ∀ c ∈ takenLater own t.heap bufs q zb mx st.data, c ∉ (sp, 96) :: (sl, 3360) :: ([(q0, 1416), (q1, 1416), (q2, 1176)] ++ columns ++ layout) := by
  obtain ⟨l1, l2, -, l4⟩ := J.from_.held
  obtain ⟨m1, m2⟩ := J.later
  have inB : ∀ c ∈ (sp, 96) :: (sl, 3360) :: ([(q0, 1416), (q1, 1416), (q2, 1176)] ++ columns ++ layout), c ∈ colXs sl sp q0 q1 q2 ∨ c ∈ columns ++ layout := fun c hc ↦ by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc ⊢
    tauto
  refine ⟨fun c hc ↦ (inB c hc).elim (fun h ↦ (J.new h).1) fun h ↦ (J.old (l1 c h)).1, ?_, m2, fun c hc hx ↦ ?_⟩
  · have nd := (List.nodup_append.mp J.at_.made.now.nd).1
    rw [List.append_assoc]
    show ([(sp, 96), (sl, 3360), (q0, 1416), (q1, 1416), (q2, 1176)] ++ (columns ++ layout)).Nodup
    refine List.nodup_append.mpr ⟨?_, l2, fun a ha b hb e ↦ ?_⟩
    · refine (List.Perm.nodup_iff ?_).mp nd
      exact (List.Perm.swap _ _ _).trans (((List.reverse_perm [(q0, 1416), (q1, 1416), (q2, 1176)]).cons _).cons _)
    · subst e
      refine (J.new (c := a) ?_).2 (l1 a hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
      tauto
  · obtain ⟨h1, h2⟩ := m1 c hc
    exact (inB c hx).elim (fun h ↦ (J.new h).2 h2) fun h ↦ l4 c h1 h

/-- A word of the frame that the stretch has made. -/
theorem col {o v : Nat} (h : (o, v) ∈ colWs sl sp q0 q1 q2) : WordAt st.data.dmem (xf mx o) 8 v := J.word (List.mem_append_right _ h)

/-- The drop of the three owners' `Vec`s. -/
theorem live_owners : vecFree st.data.dmem (xf mx 1264) = [q0] ∧ vecFree st.data.dmem (xf mx 1288) = [q1] ∧ vecFree st.data.dmem (xf mx 1312) = [q2] := by
  have f : ∀ (o n : Nat) (p : BitVec 64), 0 < n → WordAt st.data.dmem (xf mx o) 8 n → WordAt st.data.dmem (xf mx (o + 8)) 8 p.toNat → vecFree st.data.dmem (xf mx o) = [p] := fun o n p h0 h1 h2 ↦ by
    rw [vecFree_at h1 (by rwa [xf_add] at h2), ite_eq_right (by omega)]
  exact ⟨f _ 59 _ (by decide) (J.col (by simp)) (J.col (by simp)), f _ 59 _ (by decide) (J.col (by simp)) (J.col (by simp)), f _ 49 _ (by decide) (J.col (by simp)) (J.col (by simp))⟩

set_option maxHeartbeats 1000000 in
/-- **The words and the blocks that live to the end.** -/
theorem live : LiveWords own (takenLater own t.heap bufs q zb mx st.data) x W (busArgs W (sliceOf W q bo (outLen W) bi (inLen W)) (Inp mx own t.heap.blocks bytes (8 * W.layout.bytecode.length)) t) mx ⟨sp, sl, [(q0, 1416), (q1, 1416), (q2, 1176)], columns, layout, L⟩ st.data := by
  obtain ⟨_, _, _, hW⟩ := J.honest
  have hin := J.inputs_at fun _ _ ↦ rfl
  obtain ⟨-, -, -, -, -, -, i7, -, -, -, -, i12⟩ := hin
  obtain ⟨-, a2, -, -, -, -, a7, -⟩ := J.args
  have back : ∀ p : BitVec 64, BitVec.ofNat 64 p.toNat = p := fun p ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [a2, back] at i7
  rw [a7, back] at i12
  have n210 := colsL_length hW
  have fr_ : ∀ {o v : Nat}, WordAt st0.data.dmem (xf mx o) 8 v → clear runL o 8 = true → o + 8 ≤ 2888 → WordAt st.data.dmem (xf mx o) 8 v := J.fword
  obtain ⟨o0, o1, o2⟩ := J.live_owners
  have all : (LiveBlocks.mk sp sl [(q0, 1416), (q1, 1416), (q2, 1176)] columns layout L).all (colsL W).length = (sp, 96) :: (sl, 3360) :: ([(q0, 1416), (q1, 1416), (q2, 1176)] ++ columns ++ layout) := by rw [n210]; rfl
  have w144 : WordAt st.data.dmem (xf mx 144) 8 (colsL W).length := by rw [n210]; exact J.col (by simp)
  refine
    { spans := ⟨J.col (by simp), i12⟩
      slices := ⟨J.col (by simp), w144, i7⟩
      aligned := J.aligned.1 3 (by decide) (by decide)
      owners := ?_
      columns := J.live_columns
      virtual := fun i hi hp ↦ ?_
      layout := ⟨fun d hd ↦ J.from_.layoutAt.1 d fun p hp ↦ (hd p hp).trans ?_, J.from_.layoutAt.2⟩
      shape := ⟨fr_ J.from_.shape.1 (by decide) (by decide), fr_ J.from_.shape.2.1 (by decide) (by decide), fr_ J.from_.shape.2.2 (by decide) (by decide)⟩
      input := fun p hp ↦ ?_
      result := fr_ J.from_.result (by decide) (by decide)
      held := all.symm ▸ J.live_held }
  · show [q0, q1, q2] = vecFree _ (xf mx 1264) ++ (vecFree _ (xf mx 1288) ++ (vecFree _ (xf mx 1312) ++ []))
    rw [o0, o1, o2]
    rfl
  · have hi : i < 210 := lt_of_lt_of_eq hi n210
    have h := J.live_virtual hi hp
    refine ⟨?_, fun j hj hpj ↦ ?_⟩
    · show ∃ n, (((List.range 210).map fun i ↦ (sliceOf W q bo (outLen W) bi (inLen W) i).1).getD i 0, n) ∈ columns
      rw [buf hi]
      exact h.1
    · show ((List.range 210).map fun i ↦ (sliceOf W q bo (outLen W) bi (inLen W) i).1).getD j 0 ≠ ((List.range 210).map fun i ↦ (sliceOf W q bo (outLen W) bi (inLen W) i).1).getD i 0
      rw [buf hi, buf (i := j) (by omega)]
      exact h.2 j hj hpj
  · rcases hp with hp | ⟨c, hc, hp⟩
    · obtain ⟨i, hi, rfl⟩ : ∃ i < 208, p = xf mx 1896 + BitVec.ofNat 64 i := ⟨(p - xf mx 1896).toNat, hp, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
      exact J.frame (o := 1896) (n := 208) (by decide) (by decide) i hi
    · exact (J.old (J.heap_old.2.1 c (List.mem_append_right _ hc)).1).2 p hp
  · have h := J.from_.input p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact fr_ h (by decide) (by decide)

/-- **The cut at the call of `prove_balance`.** -/
theorem bus_call (hHole : HoleOff rt) : BusCall cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx W z ps σ1 T' pool' wp' sc' own (busArgs W (sliceOf W q bo (outLen W) bi (inLen W)) (Inp mx own t.heap.blocks bytes (8 * W.layout.bytecode.length)) t) q stack bufs zb st := by
  obtain ⟨t1, t2, t3, -, t5⟩ := J.from_.transcript
  have back : ∀ p : BitVec 64, BitVec.ofNat 64 p.toNat = p := fun p ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact
    { pc := J.at_.pc
      ret := by rw [bus_bounds.2]; exact J.at_.ret
      start := J.from_.start
      kept := J.cut.kept
      call := J.balance_call hHole
      data := ⟨rfl, busArgs_cols _ _ _ _⟩
      views := J.views
      transcript := ⟨t1, t2, t3, by unfold balancePs; rw [J.args.2.2.2.2.2.2.2, back], J.heap_own.2⟩
      result := J.at_.rdi
      commitment := J.commitment.1
      live := ⟨_, J.live, J.at_.rbx⟩ }

end Joined
end

#guard_axioms Joined.bus_call

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
