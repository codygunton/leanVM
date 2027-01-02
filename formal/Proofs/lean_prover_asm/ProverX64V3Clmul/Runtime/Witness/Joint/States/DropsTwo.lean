import ProverX64V3Clmul.Runtime.Witness.Joint.States.RebuildBytes
import ProverX64V3Clmul.Shim.ProveJoin.Rows.LateKit
import ProverAsm.Heavy

/-!
# What `prove_execution` drops, in the states of the last cuts

**`drops_at`**: the bytes of `RebuildBytes.lean` give `LateOwn` for the blocks `dropB`, with blocks `fb` of the callers of this lemma first. The claims, the output claim, the spans, the owners and the virtual columns have their blocks; the bus's point, its forms and the tables' claims have none there.
-/

namespace ProverAsm.Witness.RebuildCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Contract.Bus.Callees (fieldOf_of_usizeAt)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.DropGlue (vecFree vecVecFree ptrOf arrayFree VecOk)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.BusCut
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.BusEntry (hdr length_hdr vecAt_of holdsAt_append)
open ProverAsm.Witness.Commit (Ent w LayOk usizeAt_of)
open ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Witness.StepState ProverAsm.Witness.TablesCut
open ProverAsm.Statement.Whir (StackPoint)
open ProverX64V3Clmul.Shim.Drop (Within)
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-- The blocks after the claims' points, up to the columns'. -/
def midB : List (BitVec 64 × Nat) := [(aS, 0x3000), (aI, 0x400), (aW, 38400), (aB, 98304), (aSpans, 96), (ownP 0, 1536), (ownP 1, 1536), (ownP 2, 1536)]

/-- **The blocks that the code drops**, for `n` claims. -/
def dropB (n : Nat) : List (BitVec 64 × Nat) := (List.range n).map (fun i ↦ (sP i, 0x400)) ++ (midB ++ colsB)

theorem midB_ok : midB.Nodup ∧ (∀ c ∈ midB, c ∈ moreB ∨ c ∈ newO) ∧ (∀ c ∈ midB, 0x112439c0 ≤ c.1.toNat ∧ c ∉ (List.range 212).map fun i ↦ (sP i, 0x400)) := by decide +kernel

theorem sP_nodup : ((List.range 212).map fun i ↦ (sP i, 0x400)).Nodup ∧ ∀ c ∈ (List.range 212).map fun i ↦ (sP i, 0x400), 0x11684ed0 ≤ c.1.toNat := by decide +kernel

theorem newO_ge : ∀ c ∈ newO, 0x11684ed0 ≤ c.1.toNat := by decide +kernel

theorem takT_lt : ∀ c ∈ takT, c.1.toNat < 0x11684ed0 := by decide +kernel

section
variable {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {cs : List StackPoint} {o : ProverAsm.Model.Orch.OutputClaim}

/-- The blocks are the cut's. -/
theorem dropB_sub {n : Nat} (hn : n ≤ 212) : ∀ c ∈ dropB n, c ∈ ownD ∨ c ∈ newO := fun c hc ↦ by
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    exact .inr (sP_ok i (by have := List.mem_range.1 hi; omega)).2.2.2
  rcases List.mem_append.1 hc with hc | hc
  · exact (midB_ok.2.1 c hc).imp_left (List.mem_append_right _)
  · exact .inl (List.mem_append_left _ (List.mem_append_right _ (cols_ok.2.2.1 c hc).1))

theorem sP_sub {n : Nat} (hn : n ≤ 212) : ((List.range n).map fun i ↦ (sP i, 0x400)).Sublist ((List.range 212).map fun i ↦ (sP i, 0x400)) := (List.range_sublist.2 hn).map _

theorem colsB_lt : ∀ c ∈ colsB, c.1.toNat < 0x112439c0 := fun c hc ↦ by
  have := ownC_le c (List.mem_append_right _ (cols_ok.2.2.1 c hc).1)
  omega

theorem dropB_nodup (H : InMem d W z ps q) {n : Nat} (hn : n ≤ 212) : (dropB n ++ layC d).Nodup := by
  have big : ∀ c ∈ (List.range n).map (fun i ↦ (sP i, 0x400)), c ∈ (List.range 212).map fun i ↦ (sP i, 0x400) := fun c hc ↦ (sP_sub hn).subset hc
  refine List.nodup_append'.2 ⟨List.nodup_append'.2 ⟨sP_nodup.1.sublist (sP_sub hn), List.nodup_append'.2 ⟨midB_ok.1, cols_ok.1, fun c h h' ↦ ?_⟩, fun c h h' ↦ ?_⟩,
    (lay_perm H).nodup_iff.2 (nodup_of layB_apart fun b hb ↦ own_pos (List.mem_append_left _ hb)), fun c h h' ↦ ?_⟩
  · have := (midB_ok.2.2 c h).1
    have := colsB_lt c h'
    omega
  · rcases List.mem_append.1 h' with h' | h'
    · exact (midB_ok.2.2 c h').2 (big c h)
    · have := sP_nodup.2 c (big c h)
      have := colsB_lt c h'
      omega
  · have h1 := (lay_mem_at H h').2
    rcases List.mem_append.1 h with h | h
    · have := sP_nodup.2 c (big c h)
      omega
    rcases List.mem_append.1 h with h | h
    · have := (midB_ok.2.2 c h).1
      omega
    · have := (cols_ok.2.2.1 c h).2.1
      omega

/-- The opening's blocks are not among them. -/
theorem takT_off (H : InMem d W z ps q) {n : Nat} (hn : n ≤ 212) : ∀ c ∈ takT, c ∉ dropB n ++ layC d := fun c hc hx ↦ by
  have hlt := takT_lt c hc
  have key : c ∈ (liveE d).all 210 ∨ c ∈ newO := by
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact .inr (sP_ok i (by have := List.mem_range.1 hi; omega)).2.2.2
      rcases List.mem_append.1 hx with hx | hx
      · exact (midB_ok.2.1 c hx).imp_left fun h ↦ List.mem_append_left _ h
      · exact .inl (List.mem_append_right moreB (List.mem_append_left _ hx))
    · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))
  rcases key with h | h
  · rcases takT_ok.2.1 c hc with h1 | h1
    · have := takT_ok.2.2 c h1
      have := (live_le H c h).2
      omega
    · exact tak_off H c h1 h
  · have := newO_ge c h
    omega

theorem takT_own : ∀ c ∈ takT, c ∈ ownT := fun c hc ↦ (ownT_iff c).2 ((takT_ok.2.1 c hc).elim (fun h ↦ .inr (List.mem_cons_of_mem _ (List.mem_append_right _ h))) fun h ↦ .inl (List.mem_append_left _ (List.mem_append_right _ (cols_ok.2.2.2 c h).1)))

theorem filterO : ((ownT ++ newO).filter fun c ↦ c.1 = aQ ∨ c.1 = aZ) = [(aQ, 409600), (aZ, 384)] := by
  have h : ownT = ((aIn, 576) :: inputsB) ++ restB := rfl
  rw [h, List.filter_append, List.filter_append, filterT]
  decide +kernel

/-! ## The addresses -/

/-- A word of the frame, as the field of a value there. -/
theorem fld {o v : Nat} (h : UsizeAt d (fA o) v) : fieldOf d (fA o) 0 = v := fieldOf_of_usizeAt (by rwa [show off (fA o) (8 * 0) = fA o from BitVec.add_zero _])

theorem ptr0 {o : Nat} {p : BitVec 64} (h : UsizeAt d (fA o) p.toNat) : ptrOf d (fA o) 0 = p := by unfold ptrOf; rw [fld h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A `Vec` with a capacity. -/
theorem vec_one {a p : BitVec 64} {cap n : Nat} (h : VecAt d a p n ∧ UsizeAt d a cap) (h0 : 0 < cap) : vecFree d a = [p] ∧ ptrOf d a 1 = p ∧ fieldOf d a 2 = n ∧ fieldOf d a 0 = cap := by
  obtain ⟨⟨c, -, g1, g2, -⟩, g0⟩ := h
  have k0 : fieldOf d a 0 = cap := fieldOf_of_usizeAt (by rwa [show off a (8 * 0) = a from BitVec.add_zero _])
  have k1 : fieldOf d a 1 = p.toNat := fieldOf_of_usizeAt g1
  have k : ptrOf d a 1 = p := by unfold ptrOf; rw [k1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨?_, k, fieldOf_of_usizeAt g2, k0⟩
  unfold vecFree
  rw [k0, k, ite_eq_right (Nat.pos_iff_ne_zero.1 h0)]

/-- **The drops**, with the blocks `fb` first. -/
theorem drops_at [Kraken.Labels] {dx : DataMem} {M : MachineData} {own others fb : List (BitVec 64 × Nat)} {first : List (BitVec 64)} {fr : List (Nat × Nat)} (V : Vals W z ps sp q) (H : InMem d W z ps q) (F : InLive d W)
    (N : ∀ e ∈ newE cs o, HoldsAt d e.1 e.2.2) (hM : M.dmem = d) (hn : cs.length ≤ 212) (hc : ∀ p ∈ cs, p.lowPoint.length ≤ 15 ∧ p.offset < 2 ^ 64) (hown : ∀ c, c ∈ ownD ∨ c ∈ newO → c ∈ own)
    (f1 : fb.map (·.1) = first) (f2 : ∀ r ∈ fr, VecOk d (fA r.1) ∧ (fieldOf d (fA r.1) 2 ≠ 0 → ∃ c ∈ fb, Within (ptrOf d (fA r.1) 1) (r.2 * fieldOf d (fA r.1) 2) c.1 c.2))
    (f3 : ∀ c ∈ fb, c ∈ own ∧ c ∉ ownD ∧ c ∉ newO) (f4 : fb.Nodup) (ho : others.Nodup ∧ ∀ c ∈ others, c ∈ own ∧ c ∉ fb ∧ c ∉ dropB cs.length ++ layC d) :
    LateOwn own others first fr (mxC dx) 42#64 (fb ++ dropB cs.length) (layC d) L1 M := by
  have h := V.honest
  subst hM
  have wd : ∀ {k v : Nat}, (k, v) ∈ dropW → v < 2 ^ 64 → UsizeAt M.dmem (fA k) v := fun {k v} hk hv ↦ usizeAt_of (N (fA k, 8, w v) (List.mem_append_right _ (List.mem_map.2 ⟨(k, v), hk, rfl⟩))) hv
  have at' : ∀ {i : Nat} {e : Ent}, (liveF W)[i]? = some e → HoldsAt M.dmem e.1 e.2.2 := fun hi ↦ F _ (List.mem_of_getElem? hi)
  have e296 := vec_one (vecAt_of (new_at N (e := (fA 296, 24, hdr 212 aS cs.length)) 0 rfl) ⟨hn, by decide, by decide, by decide⟩) (by decide)
  have zero : ∀ k, (k, 0) ∈ dropW → fieldOf M.dmem (fA k) 0 = 0 := fun k hk ↦ fld (wd hk (by decide))
  have zero2 : ∀ k, (k + 16, 0) ∈ dropW → fieldOf M.dmem (fA k) 2 = 0 := fun k hk ↦ fieldOf_of_usizeAt (by rw [fo]; exact wd hk (by decide))
  have none : ∀ k, (k, 0) ∈ dropW → vecFree M.dmem (fA k) = [] := fun k hk ↦ by unfold vecFree; rw [zero k hk]; rfl
  have nones : ∀ k sz os, (k, 0) ∈ dropW → (k + 16, 0) ∈ dropW → vecsFree sz os M.dmem (fA k) = [] := fun k sz os h1 h2 ↦ by unfold vecsFree arrayFree; rw [none k h1, zero2 k h2]; rfl
  obtain ⟨c1, c2, c3, c4⟩ := columns_at H h
  -- the claims
  have claims : vecsFree 56 [0] M.dmem (fA 296) = (List.range cs.length).map sP ++ [aS] := by
    unfold vecsFree arrayFree
    rw [e296.1, e296.2.1, e296.2.2.1]
    congr 1
    rw [← List.flatMap_singleton' ((List.range cs.length).map sP), List.flatMap_map]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hi := List.mem_range.1 hi
    obtain ⟨k1, k2, k3, k4⟩ := sP_ok i (by omega)
    obtain ⟨l1, l2⟩ := get_short hc i
    have g := chunks_at (s := 56) cs.length (fun _ _ ↦ length_slotB _ _) (pad_at (new_at N (e := (aS, 0x3000, pad 0x3000 (chunks cs.length fun i ↦ slotB (sP i) (cs.getD i ⟨0, [], 0⟩)))) 2 rfl)) i hi
    have g1 := (holdsAt_append (holdsAt_append g).1).1
    show vecFree M.dmem (off (aS + BitVec.ofNat 64 (56 * i)) 0) ++ [] = [sP i]
    rw [List.append_nil, show off (aS + BitVec.ofNat 64 (56 * i)) 0 = off aS (56 * i) from BitVec.add_zero _]
    exact (vec_one (vecAt_of g1 ⟨by omega, by decide, k1, k2⟩) (by decide)).1
  have owners : ∀ s < 3, vecFree M.dmem (fA (1264 + 24 * s)) = [ownP s] := fun s hs ↦ by
    have := (vec_one (own_vec h (at' (i := 3) (e := (fA 1264, 72, ownHdrD W)) rfl) hs) (by decide)).1
    rwa [fo] at this
  have spans : ptrOf M.dmem (fA 96) 0 = aSpans := ptr0 (usizeAt_of (at' (i := 0) (e := (fA 96, 8, w aSpans.toNat)) rfl) (by decide))
  have out : bufFree (42#64 : BitVec 64).toNat (ptrOf M.dmem (fA 136) 0) ++ bufFree (fieldOf M.dmem (fA 88) 0) (ptrOf M.dmem (fA 232) 0) ++ bufFree (fieldOf M.dmem (fA 472) 0) (ptrOf M.dmem (fA 464) 0) = [aI, aW, aB] := by
    rw [ptr0 (p := aI) (wd (by decide +kernel) (by decide)), ptr0 (p := aW) (wd (by decide +kernel) (by decide)), ptr0 (p := aB) (wd (by decide +kernel) (by decide)), fld (v := 1600) (wd (by decide +kernel) (by decide)), fld (v := 4096) (wd (by decide +kernel) (by decide))]
    rfl
  have frees : lateFree M.dmem (mxC dx) 42#64 = (dropB cs.length).map (·.1) := by
    unfold lateFree
    simp only [xf_eq]
    rw [claims, out, show claimsFree M.dmem (fA 816) = [] from nones 816 _ _ (by decide +kernel) (by decide +kernel), none 344 (by decide +kernel), spans, ← c1]
    have f0 : ((List.range 3).flatMap fun l ↦ vecsFree 72 [0, 24] M.dmem (fA (368 + 24 * l))) = [] := List.flatMap_eq_nil_iff.2 fun l hl ↦ nones _ _ _
      ((show ∀ l ∈ List.range 3, (368 + 24 * l, 0) ∈ dropW by decide +kernel) l hl) ((show ∀ l ∈ List.range 3, (368 + 24 * l + 16, 0) ∈ dropW by decide +kernel) l hl)
    have f1 : ((List.range 3).flatMap fun s ↦ vecFree M.dmem (fA (1264 + 24 * s))) = [ownP 0, ownP 1, ownP 2] := by
      show [0, 1, 2].flatMap _ = _
      simp only [List.flatMap_cons, List.flatMap_nil, owners 0 (by decide), owners 1 (by decide), owners 2 (by decide)]
      rfl
    rw [f0, f1]
    unfold dropB midB
    simp only [List.map_append, List.map_map, List.map_cons, Function.comp_def, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  have mid : ∀ c ∈ midB, c ∈ fb ++ dropB cs.length := fun c h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))
  have empty : ∀ k sz, (k, 0) ∈ dropW → (k + 16, 0) ∈ dropW → VecOk M.dmem (fA k) ∧ (fieldOf M.dmem (fA k) 2 ≠ 0 → ∃ c ∈ fb ++ dropB cs.length, Within (ptrOf M.dmem (fA k) 1) (sz * fieldOf M.dmem (fA k) 2) c.1 c.2) := fun k sz h1 h2 ↦
    ⟨by unfold VecOk; rw [zero2 k h2]; exact Nat.zero_le _, fun hx ↦ absurd (zero2 k h2) hx⟩
  have col : ∀ k, k = 1848 ∨ k = 1872 → fieldOf M.dmem (fA k) 2 ≠ 0 → ∃ c ∈ fb ++ dropB cs.length, Within (ptrOf M.dmem (fA k) 1) (24 * fieldOf M.dmem (fA k) 2) c.1 c.2 := fun k hk hx ↦ by
    have hm : (ptrOf M.dmem (fA k) 1, 24 * fieldOf M.dmem (fA k) 2) ∈ ProverX64V3Clmul.DropGlue.vecVecReads M.dmem (fA k) := by unfold ProverX64V3Clmul.DropGlue.vecVecReads; rw [ite_eq_right hx]; exact List.mem_singleton.2 rfl
    obtain ⟨c, h1, h2⟩ := c4 _ (show (ptrOf M.dmem (fA k) 1, 24 * fieldOf M.dmem (fA k) 2) ∈ _ by rcases hk with rfl | rfl; exacts [List.mem_append_left _ hm, List.mem_append_right _ hm])
    exact ⟨c, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h1)), h2⟩
  exact {
    frees := by rw [List.map_append, f1, frees]
    rows := fun r hr ↦ by
      rw [xf_eq]
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨g1, g2⟩ := f2 r hr
        exact ⟨g1, fun hx ↦ let ⟨c, hc, h⟩ := g2 hx; ⟨c, List.mem_append_left _ hc, h⟩⟩
      · simp only [lateRows, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨by unfold VecOk; rw [e296.2.2.1, e296.2.2.2]; exact hn, fun _ ↦ ⟨(aS, 0x3000), mid _ (by decide +kernel), ?_⟩⟩
          rw [e296.2.1, e296.2.2.1]
          exact ⟨Nat.le_refl _, by show aS.toNat + 56 * cs.length ≤ aS.toNat + 0x3000; omega⟩
        · exact empty 816 48 (by decide +kernel) (by decide +kernel)
        · exact empty 368 72 (by decide +kernel) (by decide +kernel)
        · exact empty 392 72 (by decide +kernel) (by decide +kernel)
        · exact empty 416 72 (by decide +kernel) (by decide +kernel)
        · exact ⟨c2, col 1848 (.inl rfl)⟩
        · exact ⟨c3, col 1872 (.inr rfl)⟩
    layout := by rw [xf_eq]; exact ⟨layout_at H, height1⟩
    held := by
      have hd := dropB_nodup H (n := cs.length) hn
      have sub : ∀ c ∈ dropB cs.length ++ layC M.dmem, c ∈ ownD ∨ c ∈ newO := fun c hc ↦ (List.mem_append.1 hc).elim (dropB_sub hn c) fun h ↦ .inl (List.mem_append_left _ (lay_mem_at H h).1)
      rw [List.append_assoc]
      refine ⟨fun c hc ↦ (List.mem_append.1 hc).elim (fun h ↦ (f3 c h).1) fun h ↦ hown c (sub c h), List.nodup_append'.2 ⟨f4, hd, fun c h h' ↦ ?_⟩, ho.1, fun c hc ↦ ⟨(ho.2 c hc).1, fun h ↦ (List.mem_append.1 h).elim (ho.2 c hc).2.1 (ho.2 c hc).2.2⟩⟩
      exact (sub c h').elim (f3 c h).2.1 (f3 c h).2.2
    result := by rw [xf_eq]; exact wordAt H (v := 0x102000) (by decide +kernel) }

end

#guard_axioms drops_at

end ProverAsm.Witness.RebuildCut
