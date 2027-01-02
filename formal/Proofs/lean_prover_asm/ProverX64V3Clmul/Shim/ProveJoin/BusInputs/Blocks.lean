import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Start
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Bounded
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Shared
import ProverAsm.Heavy

/-!
# What the code from 3748 reads, out of `CommitReturned`

`CommitReads`: the data of `CommitReturned` in the form in which the run takes them (`commit_run`) and in which the call gives them on: the `Layout`'s lists and their buffers, the placements (`PlAt`), the two `Vec`s of virtual columns (`VirtAt`) with their buffers. `given` makes them.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Model.Bus.Balance ProverAsm.Contract.Bus.Balance
open ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows ProverAsm.Bus.X64.BodyKit ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus.X64 (PsArgs)
open NativeRustcX64.Sym (inRange_iff)
open ProverAsm.Model.End (HeapBlock fieldOf)
open ProverAsm.Statement.Whir (DataBufs)
open ProverX64V3Clmul.DropGlue (vecFree vecVecFree vecVecReads VecOk ptrOf)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (Placement)

/-- The columns of a witness, as lists. -/
abbrev colsL (W : Witness) : List (List K) := W.cols.toList.map Array.toList

theorem colsL_get (W : Witness) (i : Nat) : (colsL W).getD i [] = (W.cols.getD i #[]).toList := by
  unfold colsL
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
  cases W.cols[i]? <;> rfl

/-- A word of the frame, by its offset. -/
theorem at_fr {d : DataMem} {mx : MachineData} {a b v : Nat} (h : WordAt d (xf mx a) 8 v) (e : a = b) : WordAt d (fr mx b) 8 v := by
  subst e
  exact h

private theorem uw {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) : WordAt d a 8 v := ProverAsm.Bus.X64.wordAt_of_usizeAt h

/-- The fields of a `Vec`, by its words. -/
theorem vec_fields {d : DataMem} {a p : BitVec 64} {n : Nat} (h : VecAt d a p n) : ∃ cap, n ≤ cap ∧ cap < 2 ^ 63 ∧ fieldOf d a 0 = cap ∧ ptrOf d a 1 = p ∧ fieldOf d a 2 = n := by
  obtain ⟨cap, v1, v2, v3, v4, v5, -⟩ := h
  have z0 : fieldOf d a 0 = cap := by have := (uw v1).2; unfold fieldOf; simpa using this
  have z1 : fieldOf d a 1 = p.toNat := (uw v2).2
  exact ⟨cap, v4, v5, z0, by unfold ptrOf; rw [z1, BitVec.ofNat_toNat, BitVec.setWidth_eq], (uw v3).2⟩

theorem vecFree_vec {d : DataMem} {a p : BitVec 64} {n : Nat} (h : VecAt d a p n) (h0 : 0 < n) : vecFree d a = [p] := by
  obtain ⟨cap, h1, -, e0, e1, -⟩ := vec_fields h
  unfold vecFree
  rw [e0, e1, ite_eq_right (by omega)]

theorem vecBuf_vec {d : DataMem} {a p : BitVec 64} {n size : Nat} (h : VecAt d a p n) (h0 : 0 < n) : ∃ cap, n ≤ cap ∧ ProverAsm.Contract.Bus.LayoutDrop.vecBuf d size a = [(p, size * cap)] := by
  obtain ⟨cap, h1, -, e0, e1, -⟩ := vec_fields h
  refine ⟨cap, h1, ?_⟩
  unfold ProverAsm.Contract.Bus.LayoutDrop.vecBuf
  rw [e0, ite_eq_right (by omega)]
  exact congrArg (fun x ↦ [(x, size * cap)]) e1

/-- **A `Vec` of `Vec`s whose drop frees its blocks**: the outer buffer, and the buffers of the inner `Vec`s, which are all different. -/
theorem vecs_free {d : DataMem} {a p : BitVec 64} {n : Nat} {b : Nat → BitVec 64} {ln : Nat → Nat} (h : VecAt d a p n) (h0 : 0 < n) (hb : ∀ w < n, VecAt d (off p (24 * w)) (b w) (ln w)) (hl : ∀ w < n, 0 < ln w) :
    vecVecFree d a = (List.range n).map b ++ [p] ∧ vecVecReads d a = [(p, 24 * n)] := by
  obtain ⟨cap, h1, -, e0, e1, e2⟩ := vec_fields h
  unfold vecVecFree vecVecReads
  rw [vecFree_vec h h0, e1, e2, ite_eq_right (by omega)]
  refine ⟨congrArg (· ++ [p]) ?_, rfl⟩
  unfold ProverX64V3Clmul.DropGlue.arrayFree
  rw [List.map_eq_flatMap]
  exact List.flatMap_congr fun w hw ↦ vecFree_vec (hb w (List.mem_range.mp hw)) (hl w (List.mem_range.mp hw))

/-- **What the run and the call take of `CommitReturned`**, at the memory `d` with the blocks `own`: `pl`, `bP`, `bQ`, `bC` are the buffers of the placements and of the three lists, `po`, `pi` those of the two `Vec`s of virtual columns, whose columns are at `bo`, `bi`. -/
structure CommitReads [Host] (mx : MachineData) (own columns layout : List (BitVec 64 × Nat)) (W : Witness) (q : BitVec 64) (stack : List K) (d : DataMem) (pl po pi bP bQ bC : BitVec 64) (bo bi : Nat → BitVec 64) : Prop where
  sides : Ws mx d [(1904, bP.toNat), (1912, 59), (1928, bQ.toNat), (1936, 59), (1952, bC.toNat), (1960, 49)]
  blocks : ∃ n1 n2 n3 n4, 2360 ≤ n1 ∧ 2360 ≤ n2 ∧ 1960 ≤ n3 ∧ 5040 ≤ n4 ∧ [(bP, n1), (bQ, n2), (bC, n3), (pl, n4)].Sublist layout
  at_ : ∀ d', (∀ p, InRange (xf mx 1896) 208 p ∨ InRegions layout p → d'.get? p = d.get? p) → BlocksAt d' bP (sidesOf W.layout).1 ∧ BlocksAt d' bQ (sidesOf W.layout).2.1 ∧ BlocksAt d' bC (sidesOf W.layout).2.2
  plAt : PlAt mx own d pl q stack.length (tauOf W) (ProverAsm.Model.Witness.Columns.stackedPlacements W.layout) (qkOf W)
  outs : VirtAt mx own d 1848 36 po bo fun j ↦ ((colsL W).getD (116 + j) []).length
  ins : VirtAt mx own d 1872 27 pi bi fun j ↦ ((colsL W).getD (152 + j) []).length
  outAt : ∀ j < 36, bo j ≠ 0 ∧ (bo j).toNat % 8 = 0 ∧ KsAt d (bo j) ((colsL W).getD (116 + j) []) ∧ ∃ n, (bo j, n) ∈ columns ∧ 8 * ((colsL W).getD (116 + j) []).length ≤ n
  inAt : ∀ j < 27, bi j ≠ 0 ∧ (bi j).toNat % 8 = 0 ∧ KsAt d (bi j) ((colsL W).getD (152 + j) []) ∧ ∃ n, (bi j, n) ∈ columns ∧ 8 * ((colsL W).getD (152 + j) []).length ≤ n
  apart : ((List.range 36).map bo ++ (List.range 27).map bi).Nodup

section
variable [Host] {cd : Nat} {x : ProverAsm.Statement.Input} {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own : List (BitVec 64 × Nat)} {W : Witness} {z : List E × E} {ps : ProverAsm.Model.Transcript.ProverState} {t : PsArgs} {q : BitVec 64} {stack : List K} {bufs : DataBufs} {zb : BitVec 64}
  {columns layout : List (BitVec 64 × Nat)} {L : ProverAsm.Model.Layout.LayoutRs} {program bytes : BitVec 64} {st : MachineState}

omit [Host] in
/-- A virtual column has words. -/
theorem virt_pos {prog : LeanIsaProgram} {input : PublicInput} {e : LeanVM.Semantics.Execution prog} (hW : witness? prog input e = some W) {c : Nat} (h1 : 6 ≤ c) (h2 : c < 210) : 0 < ((colsL W).getD c []).length := by
  obtain ⟨t, ht, i, hi, rfl⟩ : ∃ t < 6, ∃ i < ProverAsm.Model.OrchA.BusFollows.widthOf t, c = LeanVM.Protocol.Verifier.globalColumnBases.getD t 0 + i := by
    have h : ∀ c < 210, 6 ≤ c → ∃ t < 6, ∃ i < ProverAsm.Model.OrchA.BusFollows.widthOf t, c = LeanVM.Protocol.Verifier.globalColumnBases.getD t 0 + i := by decide +kernel
    exact h c h2 h1
  have := (honest_cols hW t ht).2 i hi
  rw [colsL_get, Array.length_toList]
  exact lt_of_lt_of_eq (Nat.two_pow_pos _) this.symm

set_option maxHeartbeats 1000000 in
/-- **The data of `CommitReturned`.** -/
theorem given (R : CommitReturned cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx W z ps σ' T' pool' wp' sc' own t q stack bufs zb columns layout L program bytes st) (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own 0 st.data) :
    ∃ pl po pi bP bQ bC bo bi, CommitReads mx own columns layout W q stack st.data.dmem pl po pi bP bQ bC bo bi := by
  obtain ⟨⟨e, -, hW⟩, -⟩ := id R.start
  obtain ⟨hlay, hpl, hta, -⟩ := R.layoutAt
  obtain ⟨hL, hbs⟩ := hlay _ fun _ _ ↦ rfl
  obtain ⟨-, -, -, ⟨pl, vpl, hent⟩, -, -, htau, -⟩ := hL
  obtain ⟨s1, s2, s3⟩ := sides_length hW
  have hS := R.sides _ fun _ _ ↦ rfl
  obtain ⟨bP, vP, -⟩ := hS _ (by simp : (1896, (sidesOf W.layout).1) ∈ _)
  obtain ⟨bQ, vQ, -⟩ := hS _ (by simp : (1920, (sidesOf W.layout).2.1) ∈ _)
  obtain ⟨bC, vC, -⟩ := hS _ (by simp : (1944, (sidesOf W.layout).2.2) ∈ _)
  simp only [s1, s2, s3] at vP vQ vC
  have hlen : L.placements.length = 210 := by
    rw [hpl]
    unfold ProverAsm.Model.Witness.Columns.stackedPlacements
    rw [List.length_map, List.length_zipIdx]
    exact (honest_layout hW).2.2.2
  rw [hlen] at vpl
  have o1 : ∀ a b : Nat, off (xf mx a) b = xf mx (a + b) := fun a b ↦ (xf_add mx a b).symm
  have own0 : ∀ {b : BitVec 64 × Nat}, b ∈ columns ++ layout → b ∈ own := fun h ↦ R.held.1 _ h
  have bd := place_bounds hW (n := stack.length) R.commitment.2.2.2.2.2.2.2
  have hpos : 0 < stack.length := by rw [R.commitment.2.2.2.2.2.2.2]; exact (stack_pos hW).2
  obtain ⟨qb, hqb, rfl, hqn⟩ := R.commitment.2.2.1.resolve_left (by omega)
  have hsmall : stack.length < 2 ^ 60 := by have := (own_live C.start hqb).2.2.2.1; omega
  have htau2 : tauOf W < 64 := by
    have h : 2 ^ tauOf W ≤ stack.length := (Nat.le_add_left _ _).trans (bd.2.2 0 (by decide))
    by_contra hn
    have : 2 ^ 64 ≤ 2 ^ tauOf W := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have W8 : ∀ {a p : BitVec 64} {n : Nat}, VecAt st.data.dmem a p n → WordAt st.data.dmem (off a 8) 8 p.toNat ∧ WordAt st.data.dmem (off a 16) 8 n := fun ⟨_, _, v2, v3, _⟩ ↦ ⟨uw v2, uw v3⟩
  -- the virtual columns
  have V : ∀ s ∈ virtSides, ∃ (p : BitVec 64) (b : Nat → BitVec 64), VecAt st.data.dmem (xf mx s.1) p s.2.2 ∧ ∀ w < s.2.2, VecKAt st.data.dmem (off p (24 * w)) (b w) ((colsL W).getD (s.2.1 + w) []) ∧ ∃ n, (b w, n) ∈ columns ∧ 8 * ((colsL W).getD (s.2.1 + w) []).length ≤ n := fun s hs ↦ by
    obtain ⟨p, h1, h2⟩ := R.virtual s hs
    have h2' : ∀ w, ∃ b : BitVec 64, w < s.2.2 → VecKAt st.data.dmem (off p (24 * w)) b ((colsL W).getD (s.2.1 + w) []) ∧ ∃ n, (b, n) ∈ columns ∧ 8 * ((colsL W).getD (s.2.1 + w) []).length ≤ n := fun w ↦ by
      by_cases hw : w < s.2.2
      · obtain ⟨b, hb⟩ := h2 w hw
        exact ⟨b, fun _ ↦ hb⟩
      · exact ⟨0, fun h ↦ absurd h hw⟩
    choose b hb using h2'
    exact ⟨p, b, h1, hb⟩
  obtain ⟨po, bo, vo, ho⟩ := V (1848, 116, 36) (by simp [virtSides])
  obtain ⟨pi, bi, vi, hi⟩ := V (1872, 152, 27) (by simp [virtSides])
  have fo := vecs_free vo (by decide) (fun w hw ↦ (ho w hw).1.1) fun w hw ↦ virt_pos hW (by simp only; omega) (by simp only at hw ⊢; omega)
  have fi := vecs_free vi (by decide) (fun w hw ↦ (hi w hw).1.1) fun w hw ↦ virt_pos hW (by simp only; omega) (by simp only at hw ⊢; omega)
  obtain ⟨c1, -, -, c4⟩ := R.columnsAt
  rw [fo.1, fi.1] at c1
  rw [fo.2, fi.2] at c4
  have c4o : ∃ c ∈ columns, Shim.Drop.Within po (24 * 36) c.1 c.2 := c4 _ (List.mem_append_left _ List.mem_cons_self)
  have c4i : ∃ c ∈ columns, Shim.Drop.Within pi (24 * 27) c.1 c.2 := c4 _ (List.mem_append_right _ List.mem_cons_self)
  simp only at c1
  have cnd : (columns.map (·.1)).Nodup := by
    have hn := (List.nodup_append.mp R.held.2.1).1
    exact List.Nodup.map_on (fun a ha b hb e ↦ C.addr (own0 (List.mem_append_left _ ha)) (own0 (List.mem_append_left _ hb)) e) hn
  -- an outer buffer is a block
  have outer : ∀ {p : BitVec 64} {n : Nat}, 0 < n → p ∈ columns.map (·.1) → (∃ c ∈ columns, Shim.Drop.Within p (24 * n) c.1 c.2) → ∃ z, (p, z) ∈ own ∧ 24 * n ≤ z := fun {p n} hn hp ⟨c, hc, w1, w2⟩ ↦ by
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hp
    have h1 := own0 (List.mem_append_left layout hc)
    have h2 := own0 (List.mem_append_left layout hc')
    have hw := (own_live C.start h1).2.1
    unfold NoWrap at hw
    have e : c' = c := own_eq C.start h2 h1 (ProverAsm.Runtime.inRange_self (a := c'.1) (own_live C.start h2).2.2.2.2.1) ((inRange_iff hw).mpr ⟨w1, by omega⟩)
    subst e
    exact ⟨c'.2, h2, by omega⟩
  -- the layout's buffers
  obtain ⟨n1, g1, e1⟩ := vecBuf_vec (size := 40) vP (by decide)
  obtain ⟨n2, g2, e2⟩ := vecBuf_vec (size := 40) vQ (by decide)
  obtain ⟨n3, g3, e3⟩ := vecBuf_vec (size := 40) vC (by decide)
  obtain ⟨n4, g4, e4⟩ := vecBuf_vec (size := 24) vpl (by decide)
  have hsub : [(bP, 40 * n1), (bQ, 40 * n2), (bC, 40 * n3), (pl, 24 * n4)].Sublist layout := by
    rw [hbs]
    unfold ProverAsm.Contract.Bus.LayoutDrop.layoutBlocks ProverAsm.Contract.Bus.LayoutDrop.blocksVecBlocks
    have o24 : off (xf mx 1896) 24 = xf mx 1920 := o1 1896 24
    have o48 : off (xf mx 1896) 48 = xf mx 1944 := o1 1896 48
    rw [o24, o48, e1, e2, e3, e4]
    show ((([(bP, 40 * n1)] ++ [(bQ, 40 * n2)]) ++ [(bC, 40 * n3)]) ++ [(pl, 24 * n4)]).Sublist _
    exact List.Sublist.append (List.Sublist.append (List.Sublist.append (List.sublist_append_right _ _) (List.sublist_append_right _ _)) (List.sublist_append_right _ _)) (List.Sublist.refl _)
  refine ⟨pl, po, pi, bP, bQ, bC, bo, bi, ?_, ⟨_, _, _, _, by omega, by omega, by omega, by omega, hsub⟩, fun d' hd ↦ ?_, ?_, ⟨?_, ?_, fun j hj ↦ ?_⟩, ⟨?_, ?_, fun j hj ↦ ?_⟩, fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · intro p hp
    obtain ⟨p1, p2⟩ := W8 vP
    obtain ⟨q1, q2⟩ := W8 vQ
    obtain ⟨c1, c2⟩ := W8 vC
    rw [o1] at p1 p2 q1 q2 c1 c2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [at_fr p1 rfl, at_fr p2 rfl, at_fr q1 rfl, at_fr q2 rfl, at_fr c1 rfl, at_fr c2 rfl]
  · have same : ∀ {o : Nat} {p p' : BitVec 64} {n : Nat}, 1896 ≤ o → o + 24 ≤ 2104 → VecAt st.data.dmem (xf mx o) p n → VecAt d' (xf mx o) p' n → p' = p := fun {o p p' n} h1 h2 ⟨_, _, v, _⟩ ⟨_, _, v', _⟩ ↦ by
      refine BitVec.eq_of_toNat_eq (ProverAsm.Contract.Layout.usize_unique v' (ProverAsm.Bus.X64.UsizeAt.of_eq v fun i hi ↦ hd _ (.inl ?_)))
      rw [o1, ← xf_add, show o + 8 + i = 1896 + (o + 8 + i - 1896) by omega, xf_add]
      exact inRange_lt' (by omega)
    have hS := R.sides d' hd
    obtain ⟨b1, v1, h1⟩ := hS _ (by simp : (1896, (sidesOf W.layout).1) ∈ _)
    obtain ⟨b2, v2, h2⟩ := hS _ (by simp : (1920, (sidesOf W.layout).2.1) ∈ _)
    obtain ⟨b3, v3, h3⟩ := hS _ (by simp : (1944, (sidesOf W.layout).2.2) ∈ _)
    simp only [s1, s2, s3] at v1 v2 v3
    obtain rfl := same (by decide) (by decide) vP v1
    obtain rfl := same (by decide) (by decide) vQ v2
    obtain rfl := same (by decide) (by decide) vC v3
    exact ⟨h1, h2, h3⟩
  · refine ⟨fun p hp ↦ ?_, ⟨24 * n4, own0 (List.mem_append_right _ (hsub.subset (by simp))), by omega⟩, fun i hi ↦ ?_, bd.1, bd.2.1, bd.2.2, htau2, hsmall⟩
    · obtain ⟨p1, p2⟩ := W8 vpl
      obtain ⟨q1, q2⟩ := W8 R.commitment.2.1.1
      simp only [o1] at p1 p2 q1 q2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact at_fr p2 rfl
      · exact at_fr p1 rfl
      · have h := uw (htau 5 (by decide))
        have e : L.taus[5] = tauOf W := by
          unfold tauOf
          rw [← hta, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some]
          rfl
        rw [e, o1, o1] at h
        exact at_fr h rfl
      · exact at_fr q1 rfl
      · exact at_fr q2 rfl
    · have h := hent i (by omega)
      have e : (ProverAsm.Model.Witness.Columns.stackedPlacements W.layout).getD i none = L.placements[i]'(by omega) := by
        rw [← hpl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have o2 : ∀ x y, off (off pl x) y = pl + BitVec.ofNat 64 (x + y) := fun x y ↦ by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e]
      cases hc : L.placements[i]'(by omega) with
      | none => rw [hc] at h; exact uw h
      | some p =>
        rw [hc] at h
        obtain ⟨h1, h2, h3⟩ := h
        rw [o2] at h2 h3
        exact ⟨uw h1, uw h2, uw h3⟩
  · have h := W8 vo
    rw [o1, o1] at h
    exact ⟨at_fr h.1 rfl, at_fr h.2 rfl⟩
  · exact outer (by decide) (by rw [c1]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) c4o
  · obtain ⟨⟨⟨_, -, v2, v3, -⟩, -⟩, -⟩ := ho j hj
    have o2 : ∀ x y, off (off po x) y = po + BitVec.ofNat 64 (x + y) := fun x y ↦ by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [o2] at v2 v3
    exact ⟨uw v2, uw v3⟩
  · have h := W8 vi
    rw [o1, o1] at h
    exact ⟨at_fr h.1 rfl, at_fr h.2 rfl⟩
  · exact outer (by decide) (by rw [c1]; exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)) c4i
  · obtain ⟨⟨⟨_, -, v2, v3, -⟩, -⟩, -⟩ := hi j hj
    have o2 : ∀ x y, off (off pi x) y = pi + BitVec.ofNat 64 (x + y) := fun x y ↦ by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [o2] at v2 v3
    exact ⟨uw v2, uw v3⟩
  · obtain ⟨⟨⟨_, -, -, -, -, -, h1, h2⟩, h3⟩, h4⟩ := ho j hj
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨⟨⟨_, -, -, -, -, -, h1, h2⟩, h3⟩, h4⟩ := hi j hj
    exact ⟨h1, h2, h3, h4⟩
  · rw [c1] at cnd
    refine cnd.sublist ?_
    exact List.Sublist.append (List.sublist_append_left _ _) (List.sublist_append_left _ _)

end

#guard_axioms given

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
