module

public import ProverX64V3Clmul.Execute.ExecOnce.PartsInv
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the parts' loop (492 to 925)

- `PCx`, `PartsH`: the loop's data and what it asks of them;
- `PSt`: after `t` parts, whatever the memory: the model's renumbering, and three bounds;
- `At492`, `At800`, `At849`: the loop's head, a part's names done, its ids pushed and its buffers freed;
- `part_names`, `part_ids`, `part_next`: the three thirds of a turn;
- `parts_loop`: every part, to the slots' drop (925), or an allocation failure.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (RenState renameStep renumberStep noMark)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr)

@[expose] public section

/-- **The loop's data**: `T` parts in the slots at `sp`, `hint_streams`' buffer at `hp` of capacity `K`, the other
blocks `E0` with their fact `G0`; the witness, `we` its entries' pointers and counts. -/
structure PCx where
  T : Nat
  K : Nat
  sp : BitVec 64
  hp : BitVec 64
  E0 : List Region
  G0 : DataMem → Prop
  ph : Nat → PartHdr
  part : Nat → PartT
  pn : Nat → Nat → BitVec 64
  we : Nat → BitVec 64 × Nat
  wit : List (String × List (List LeanVM.Parameters.E))

/-- The blocks that stay. -/
def PCx.E (x : PCx) : List Region := hsBlk x.K x.hp ++ x.E0

/-- The memory before part `t`, `hsv` in `hint_streams`. -/
def PCx.Mem (x : PCx) (t : Nat) (hsv : List Nat) : DataMem → Prop :=
  PartsM (MIds x.G0 x.hp hsv) x.sp x.ph x.part x.pn x.T t

/-- `f` summed over the parts from `t` on. -/
def leftSum (f : PartT → Nat) (x : PCx) (t : Nat) : Nat := ((List.range' t (x.T - t)).map fun q ↦ f (x.part q)).sum

/-- The model's state after `t` parts. -/
def modelAt (x : PCx) (t : Nat) : RenState :=
  (List.range t).foldl (fun st q ↦ renumberStep x.wit st (x.part q)) ([], [], [], [], false)

/-- **What the loop asks of its data.** -/
structure PartsH [Kraken.Labels] (c : Call) (g0 : Nat → BitVec 64) (x : PCx) : Prop where
  held : HeldM c x.E0 x.G0
  slots : x.T ≠ 0 → (x.sp, 56 * x.T) ∈ x.E0
  sp : g0 48 = x.sp
  cnt : g0 49 = BitVec.ofNat 64 x.T
  cap : x.K < 2 ^ 62
  ids : ∀ q < x.T, ∀ s ∈ (x.part q).2.1, s = noMark ∨ s < (x.part q).1.length
  ok : ∀ q < x.T, ∀ i (hi : i < (x.part q).1.length), NameOk c (x.pn q i) (x.part q).1[i].1
  off : ∀ q < x.T, ∀ i (hi : i < (x.part q).1.length), 0 < (x.part q).1[i].1.utf8ByteSize →
    Apart (x.pn q i) (x.part q).1[i].1.utf8ByteSize c.res 296 ∧ Apart (x.pn q i) (x.part q).1[i].1.utf8ByteSize c.vec 24
  rh : RhOk c x.G0
  wok : WitOk c x.G0 x.we

/-- **After `t` parts**, whatever the memory. -/
structure PSt (c : Call) (x : PCx) (t : Nat) (H : StrHdr) (ss : List StrE) (ps hsv : List Nat) : Prop where
  emp : EmpOk c H ss
  ent : ∀ en ∈ ss, EntOk c x.we en.1 en.2.1 en.2.2
  cnt : ss.length + leftSum (·.1.length) x t < 2 ^ 32
  sum : ps.sum + leftSum (fun p ↦ (p.1.map (·.2)).sum) x t < 2 ^ 64
  room : hsv.length + leftSum (·.2.1.length) x t ≤ x.K
  mod : ∃ strs pr, (ss.map (·.1), strs, ps, hsv, pr) = modelAt x t

/-- The flag `printing` after `t` parts. -/
def prV (x : PCx) (t : Nat) : BitVec 64 := BitVec.ofNat 64 (modelAt x t).2.2.2.2.toNat

/-- **The ghosts of `hint_streams` and of `printing`** after `t` parts: the length, the capacity, the buffer; the flag. -/
structure HsG (x : PCx) (t n : Nat) (g : Nat → BitVec 64) : Prop where
  g66 : g 66 = BitVec.ofNat 64 n
  g69 : g 69 = BitVec.ofNat 64 x.K
  g70 : g 70 = x.hp
  g67 : g 67 = prV x t

/-- **At the loop's head** (492), before part `t`. -/
def At492 [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (g0 : Nat → BitVec 64) (x : PCx) (t : Nat)
    (st : MachineState) : Prop :=
  ∃ (H : StrHdr) (ss : List StrE) (ps : List Nat) (tm : String → Option Nat) (hsv : List Nat) (g : Nat → BitVec 64),
    StrA c (RemBlk x.ph x.T t ++ x.E) (x.Mem t hsv) H ss ps tm ∧ PSt c x t H ss ps hsv ∧ StrG H ss.length g ∧
    HsG x t hsv.length g ∧ g 71 = (x.ph t).names.cap ∧
    AtD k c D lp79 (PHead c g0 (H.blocks ++ (RemBlk x.ph x.T t ++ x.E)) (StrM c (x.Mem t hsv) H ss ps)
      (x.sp + BitVec.ofNat 64 (56 * t))) g st

/-- What a part's ids need: the parts left, `hint_streams`, the part's ids and its names' global ids. -/
def MidMem (x : PCx) (t : Nat) (hsv : List Nat) (gp : BitVec 64) (gl : List Nat) : DataMem → Prop :=
  MIds (fun d ↦ x.Mem (t + 1) hsv d ∧ IdsAt d (x.ph t).ids.ptr (x.part t).2.1) gp gl

/-- **At a part's ids** (800): its names in the streams, `gl` their global ids at ghost 72. -/
def At800 [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (g0 : Nat → BitVec 64) (x : PCx) (t : Nat)
    (st : MachineState) : Prop :=
  ∃ (H : StrHdr) (ss : List StrE) (ps : List Nat) (tm : String → Option Nat) (hsv gl : List Nat)
    (g2 g : Nat → BitVec 64),
    StrA c (hsBlk (x.part t).1.length (g 72) ++ ((x.ph t).ids.block 4 ++ (RemBlk x.ph x.T (t + 1) ++ x.E)))
      (MidMem x t hsv (g 72) gl) H ss ps tm ∧
    PSt c x (t + 1) H ss ps (hsv ++ (x.part t).2.1.map (gidOf gl)) ∧ gl.length = (x.part t).1.length ∧
    (∀ s ∈ gl, s < 2 ^ 32) ∧ (x.part t).1.length < 2 ^ 32 ∧ StrG H ss.length g ∧ HsG x (t + 1) hsv.length g ∧
    g 55 = x.sp + BitVec.ofNat 64 (56 * t) ∧ (x.part t).2.1.length ≤ (x.ph t).ids.cap.toNat ∧
    4 * (x.ph t).ids.cap.toNat < 2 ^ 63 ∧
    AtD k c D c800 (PIds c g0 g2 (H.blocks ++ ((x.ph t).ids.block 4 ++ (RemBlk x.ph x.T (t + 1) ++ x.E)))
      (StrM c (MidMem x t hsv (g 72) gl) H ss ps) (x.ph t) (x.part t)) g st

/-- **A part done** (at the cut `A`): `t + 1` parts in the streams. -/
def AtDone [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (A : Cut2) (g0 : Nat → BitVec 64) (x : PCx) (t : Nat)
    (Q : (Nat → BitVec 64) → Prop) (st : MachineState) : Prop :=
  ∃ (H : StrHdr) (ss : List StrE) (ps : List Nat) (tm : String → Option Nat) (hsv : List Nat) (g : Nat → BitVec 64),
    StrA c (RemBlk x.ph x.T t ++ x.E) (x.Mem t hsv) H ss ps tm ∧ PSt c x t H ss ps hsv ∧ StrG H ss.length g ∧
    HsG x t hsv.length g ∧ Q g ∧
    AtD k c D A (PAft c g0 (H.blocks ++ (RemBlk x.ph x.T t ++ x.E)) (StrM c (x.Mem t hsv) H ss ps)) g st

end

public section

/-! ## The model and the bounds -/

theorem leftSum_succ {f : PartT → Nat} {x : PCx} {t : Nat} (ht : t < x.T) :
    leftSum f x t = f (x.part t) + leftSum f x (t + 1) := by
  unfold leftSum
  rw [show x.T - t = (x.T - (t + 1)) + 1 by omega, List.range'_succ, List.map_cons, List.sum_cons]

theorem modify_le (v : Nat) : ∀ (ps : List Nat) (s : Nat), (ps.modify s (· + v)).sum ≤ ps.sum + v
  | [], _ => by simp
  | a :: ps, 0 => by
    rw [List.modify_zero_cons, List.sum_cons, List.sum_cons]
    omega
  | a :: ps, s + 1 => by
    have := modify_le v ps s
    rw [List.modify_succ_cons, List.sum_cons, List.sum_cons]
    omega

/-- A part's names add a stream and their pops at most. -/
theorem rename_le {wit : List (String × List (List LeanVM.Parameters.E))} : ∀ (nm : List (String × Nat)) (st : RSt),
    (nm.foldl (renameStep wit) st).1.length ≤ st.1.length + nm.length ∧
      (nm.foldl (renameStep wit) st).2.2.1.sum ≤ st.2.2.1.sum + (nm.map (·.2)).sum
  | [], _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | (s, v) :: nm, (sn, strs, ps, ids) => by
    have h := rename_le (wit := wit) nm (renameStep wit (sn, strs, ps, ids) (s, v))
    have h1 : (renameStep wit (sn, strs, ps, ids) (s, v)).1.length ≤ sn.length + 1 ∧
        (renameStep wit (sn, strs, ps, ids) (s, v)).2.2.1.sum ≤ ps.sum + v := by
      unfold renameStep
      dsimp only
      split
      · exact ⟨Nat.le_succ _, modify_le _ _ _⟩
      · refine ⟨by rw [List.length_append, List.length_singleton], Nat.le_trans (modify_le _ _ _) ?_⟩
        rw [List.sum_append, List.sum_singleton, Nat.add_zero]
    rw [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons]
    dsimp only
    omega

/-- The renaming does not look at the streams' entries. -/
theorem rename_strs {wit : List (String × List (List LeanVM.Parameters.E))} : ∀ (nm : List (String × Nat))
    {sn sn' : List String} {s0 s1 : List ProverAsm.Model.Execute.Stream} {ps ps' ids ids' : List Nat},
    (sn', s1, ps', ids') = nm.foldl (renameStep wit) (sn, s0, ps, ids) → ∀ s2, ∃ s3,
      (sn', s3, ps', ids') = nm.foldl (renameStep wit) (sn, s2, ps, ids)
  | [], _, _, _, _, _, _, _, _, h, s2 => by
    simp only [List.foldl_nil, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl, rfl⟩ := h
    exact ⟨s2, rfl⟩
  | (s, v) :: nm, sn, _, _, _, _, _, _, _, h, s2 => by
    rw [List.foldl_cons] at h ⊢
    unfold renameStep at h ⊢
    dsimp only at h ⊢
    by_cases hc : sn.findIdx (· == s) < sn.length
    · simp only [hc, ↓reduceIte] at h ⊢
      exact rename_strs nm h _
    · simp only [hc, ↓reduceIte] at h ⊢
      exact rename_strs nm h _

/-- **The state after one more part**, its names as the model renames them, `gl` their global ids. -/
theorem PSt.next {c : Call} {x : PCx} {t : Nat} {H H' : StrHdr} {ss ss' : List StrE} {ps ps' hsv gl : List Nat}
    (h : PSt c x t H ss ps hsv) (ht : t < x.T) (hE : EmpOk c H' ss')
    (hent : ∀ en ∈ ss', EntOk c x.we en.1 en.2.1 en.2.2)
    (hm : ∀ strs, ∃ strs', (ss'.map (·.1), strs', ps', gl) =
      (x.part t).1.foldl (renameStep x.wit) (ss.map (·.1), strs, ps, [])) :
    PSt c x (t + 1) H' ss' ps' (hsv ++ (x.part t).2.1.map (gidOf gl)) := by
  obtain ⟨strs, pr, hmod⟩ := h.mod
  obtain ⟨strs', hm'⟩ := hm strs
  obtain ⟨b1, b2⟩ := rename_le (wit := x.wit) (x.part t).1 (ss.map (·.1), strs, ps, [])
  rw [← hm'] at b1 b2
  dsimp only at b1 b2
  rw [List.length_map, List.length_map] at b1
  have h1 := h.cnt
  have h2 := h.sum
  have h3 := h.room
  rw [leftSum_succ ht] at h1 h2 h3
  refine ⟨hE, hent, by omega, by omega, ?_, strs', pr || (x.part t).2.2, ?_⟩
  · rw [List.length_append, List.length_map]
    omega
  · unfold modelAt at hmod ⊢
    rw [List.range_succ, List.foldl_append, ← hmod, List.foldl_cons, List.foldl_nil]
    unfold renumberStep
    dsimp only
    rw [← hm']
    rfl

/-! ## Blocks and memory -/

section
variable {c : Call} {bl bl' : List Region} {M M' : DataMem → Prop}

/-- Ids in a block of the function's. -/
theorem idsAt_held {p : BitVec 64} {n : Nat} {ids : List Nat} (hb : ids ≠ [] → (p, 4 * n) ∈ bl) (hle : ids.length ≤ n) :
    HeldM c bl fun d ↦ IdsAt d p ids := fun d d' hs h q hq ↦
  word_same (h q hq) fun j hj ↦ hs _ (held_blk (X := (p, 4 * n)) (hb fun e ↦ by
    rw [e] at hq
    exact absurd hq (Nat.not_lt_zero _)) (o := 4 * q) (n := 4) (by show _ ≤ 4 * n; omega) j hj)

theorem held_and (h : HeldM c bl M) (h' : HeldM c bl M') : HeldM c bl fun d ↦ M d ∧ M' d := fun d d' hs hd ↦
  ⟨h d d' hs hd.1, h' d d' hs hd.2⟩

theorem mem_hsBlk {K : Nat} {p : BitVec 64} (h : K ≠ 0) : (p, 4 * K) ∈ hsBlk K p := by
  rw [hsBlk_pos h]
  exact List.mem_singleton_self _

/-- The same blocks in another order, a weaker fact. -/
theorem PAft.perm [Kraken.Labels] {g0 g : Nat → BitVec 64} {d : MachineData} (h : PAft c g0 bl M g d)
    (hb : ∀ b, b ∈ bl' ↔ b ∈ bl) (hM : ∀ d, M d → M' d) : PAft c g0 bl' M' g d :=
  { df := h.df
    ghosts := h.ghosts
    rt := let ⟨σ', hrt⟩ := h.rt; ⟨σ', rtNow_mem hrt hb⟩
    mem := hM _ h.mem }

end

section
variable [Kraken.Labels] {c : Call} {g0 : Nat → BitVec 64} {x : PCx} {t : Nat} {hsv : List Nat} {B : List Region}

/-- **The memory before part `t` reads the parts' blocks, `hint_streams` and the rest.** -/
theorem PartsH.mem_held (h : PartsH c g0 x) (hle : hsv.length ≤ x.K) (hB : ∀ X ∈ RemBlk x.ph x.T t ++ x.E, X ∈ B) :
    HeldM c B (x.Mem t hsv) := by
  have hE : ∀ X ∈ x.E, X ∈ B := fun X hX ↦ hB X (List.mem_append_right _ hX)
  refine partsM_held (held_and (h.held.mono fun X hX ↦ hE X (List.mem_append_right _ hX))
    (idsAt_held (n := x.K) (fun h0 ↦ ?_) hle)) (fun ht ↦ hE _ (List.mem_append_right _ (h.slots (by omega))))
    (fun X hX ↦ hB X (List.mem_append_left _ hX)) h.ok
  refine hE _ (List.mem_append_left _ (mem_hsBlk fun hK ↦ h0 (List.length_eq_zero_iff.mp ?_)))
  omega

end

/-- The flag after one more part. -/
theorem prV_succ {x : PCx} {t : Nat} : prV x (t + 1) = prnG (prV x t) (x.part t).2.2 := by
  have h : (modelAt x (t + 1)).2.2.2.2 = ((modelAt x t).2.2.2.2 || (x.part t).2.2) := by
    unfold modelAt
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  unfold prV
  rw [h]
  cases (modelAt x t).2.2.2.2 <;> cases (x.part t).2.2 <;> decide

theorem HsG.of {x : PCx} {t t' n : Nat} {g g' : Nat → BitVec 64} (h : HsG x t n g) (h67 : g' 67 = prV x t')
    (hk : ∀ j, 66 ≤ j → j ≤ 70 → j ≠ 67 → j ≠ 68 → g' j = g j) : HsG x t' n g' :=
  ⟨(hk 66 (by decide) (by decide) (by decide) (by decide)).trans h.g66,
    (hk 69 (by decide) (by decide) (by decide) (by decide)).trans h.g69,
    (hk 70 (by decide) (by decide) (by decide) (by decide)).trans h.g70, h67⟩

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {g0 : Nat → BitVec 64} {x : PCx} {t : Nat}
  {st : MachineState}

/-! ## The names (492 to 800) -/

/-- **A part's names**, from the loop's head to its ids. -/
theorem part_names (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hrh : StrRehashSpec c.rt c.S)
    (hbcmp : BcmpSpec c.S) (hdk : DfKept) (hgs : GrowOneSpecForAlloc blockGrowOneSym 40 8 c.rt c.S)
    (hgp : GrowOneSpecForAlloc usizeGrowOneSym 8 8 c.rt c.S) (hfree : FreeSpec c.rt c.S) (hmal : MallocSpec c.rt c.S)
    (hx : PartsH c g0 x) (ht : t < x.T) (hA : At492 k c D g0 x t st) :
    Eventually (step1 Host.exe) (fun st' ↦ At800 k c D g0 x t st' ∨ AtAllocFailure st') st := by
  obtain ⟨H, ss, ps, tm, hsv, g, hS, hst, hG, hH, h71, hA⟩ := hA
  -- the part's blocks first
  have hbl : RemBlk x.ph x.T t ++ x.E = (x.ph t).names.block 24 ++
      ((x.ph t).ids.block 4 ++ (RemBlk x.ph x.T (t + 1) ++ x.E)) := by
    rw [remBlk_succ ht, List.append_assoc, List.append_assoc]
  rw [hbl] at hS hA
  have hP : PHead c g0 (H.blocks ++ ((x.ph t).names.block 24 ++ ((x.ph t).ids.block 4 ++
    (RemBlk x.ph x.T (t + 1) ++ x.E)))) (StrM c (x.Mem t hsv) H ss ps) (x.sp + BitVec.ofNat 64 (56 * t)) g
    st.data := hA.p
  have hpart : ∀ d, x.Mem t hsv d → PartF d (x.sp + BitVec.ofNat 64 (56 * t)) (x.ph t) (x.part t) (x.pn t) :=
    fun d hd ↦ hd.2 t (Nat.le_refl _) ht
  obtain ⟨-, -, -, ⟨-, -, -, ile⟩, ilt, -, -⟩ := (hpart _ hP.mem.1).at'
  have hroom := hst.room
  have hcnt := hst.cnt
  have hsum := hst.sum
  rw [leftSum_succ ht] at hcnt hsum
  have hMr : HeldM c ((x.ph t).ids.block 4 ++ (RemBlk x.ph x.T (t + 1) ++ x.E)) fun d ↦
      x.Mem (t + 1) hsv d ∧ IdsAt d (x.ph t).ids.ptr (x.part t).2.1 :=
    held_and (hx.mem_held (by omega) fun _ hX ↦ List.mem_append_right _ hX)
      (idsAt_held (n := (x.ph t).ids.cap.toNat) (fun h0 ↦ List.mem_append_left _ (by
        rw [vec_block (n := (x.part t).2.1.length) (List.length_pos_iff.mpr h0) ile]
        exact List.mem_singleton_self _)) ile)
  have hbr : ∀ d, x.Mem t hsv d → x.Mem (t + 1) hsv d ∧ IdsAt d (x.ph t).ids.ptr (x.part t).2.1 := fun d hd ↦
    ⟨hd.next, (hpart d hd).at'.2.2.2.2.2.1⟩
  have hX : (x.sp, 56 * x.T) ∈ H.blocks ++ ((x.ph t).names.block 24 ++ ((x.ph t).ids.block 4 ++
      (RemBlk x.ph x.T (t + 1) ++ x.E))) :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (hx.slots (by omega))))))
  refine (lp79_step hp he hl hmal (h := x.ph t) (part := x.part t) hX (o := 56 * t) rfl (by show _ ≤ 56 * x.T; omega)
    hS.heldM (fun d hd ↦ (hpart d hd.1).at') hA).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨g1, hA1⟩ | ⟨g1, hA1⟩
  · -- no name
    have hP1 : PIds0 c g0 g _ _ (x.ph t) (x.part t) g1 st1.data := hA1.p
    have hn0 : (x.part t).1.length = 0 := hP1.none
    have hnil : (x.part t).1 = [] := List.length_eq_zero_iff.mp hn0
    have hperm : (H.blocks ++ ((x.ph t).names.block 24 ++ ((x.ph t).ids.block 4 ++
        (RemBlk x.ph x.T (t + 1) ++ x.E)))).Perm ((x.ph t).names.block 24 ++ (H.blocks ++ ((x.ph t).ids.block 4 ++
        (RemBlk x.ph x.T (t + 1) ++ x.E)))) := List.perm_iff_count.mpr fun a ↦ by
      simp only [List.count_append]
      omega
    have hnd := hperm.nodup_iff.mp hS.nd
    have hS' : ∀ p, StrA c (hsBlk (x.part t).1.length p ++ ((x.ph t).ids.block 4 ++ (RemBlk x.ph x.T (t + 1) ++ x.E)))
        (MidMem x t hsv p []) H ss ps tm := fun p ↦ by
      have e : hsBlk (x.part t).1.length p = [] := by simp [hsBlk, hn0]
      rw [e, List.nil_append]
      exact ⟨hS.ok, (List.nodup_append.mp hnd).2.1, fun d d' hs hd ↦
        ⟨hMr d d' hs hd.1, fun q hq ↦ absurd hq (Nat.not_lt_zero _)⟩⟩
    have hSr : StrA c ((x.ph t).ids.block 4 ++ (RemBlk x.ph x.T (t + 1) ++ x.E))
        (fun d ↦ x.Mem (t + 1) hsv d ∧ IdsAt d (x.ph t).ids.ptr (x.part t).2.1) H ss ps tm :=
      ⟨hS.ok, (List.nodup_append.mp hnd).2.1, hMr⟩
    refine (c861_step hp he hl hfree (bl := H.blocks ++ ((x.ph t).ids.block 4 ++ (RemBlk x.ph x.T (t + 1) ++ x.E)))
      (M := StrM c (x.Mem t hsv) H ss ps) (g1 := g) h71 (fun b hb hb' ↦ (List.nodup_append.mp hnd).2.2 b hb b hb' rfl)
      (hS.heldM.mono fun _ hY ↦ hperm.mem_iff.mp hY) hSr.heldM (fun d hd ↦ ⟨hbr d hd.1, hd.2⟩)
      { hA1 with
        p :=
          { toPAft := hP1.toPAft.perm (fun b ↦ hperm.symm.mem_iff) fun _ hd ↦ hd
            hdr := hP1.hdr
            none := hn0 } }).mono fun st2 ⟨g2, hA2⟩ ↦ .inl ?_
    have hP2 : PIds c g0 g _ _ (x.ph t) (x.part t) g2 st2.data := hA2.p
    have hk := hP2.hdr.keep
    refine ⟨H, ss, ps, tm, hsv, [], g, g2, hS' _, hst.next ht hst.emp hst.ent fun strs ↦ ⟨strs, ?_⟩, hn0.symm,
      fun _ hs ↦ absurd hs List.not_mem_nil, by omega, hG.of fun q _ hq ↦ hk q (by omega) (by omega),
      hH.of (hP2.hdr.prnt.trans (by rw [hH.g67, prV_succ])) fun j _ h2 h3 _ ↦ hk j (by omega) h3,
      (hk 55 (by decide) (by decide)).trans hP.part, ile, ilt,
      { hA2 with
        p :=
          { hP2 with
            mem := ⟨⟨hP2.mem.1, fun q hq ↦ absurd hq (Nat.not_lt_zero _)⟩, hP2.mem.2⟩ } }⟩
    rw [hnil]
    rfl
  · -- some names
    have hP1 : PIdRet c g0 g _ _ (x.ph t) (x.part t) g1 st1.data := hA1.p
    have hpos : (x.part t).1.length ≠ 0 := hP1.some
    refine (c514_step hp he hl (fun _ hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) hS.heldM
      (fun d hd ↦ (hpart d hd.1).at') hA1).bind fun st2 h2 ↦ h2.elim (fun ⟨g2, hA2⟩ ↦ ?_) fun h2 ↦ .done _ (.inr h2)
    have hN := PartF.nms (h := x.ph t) (part := x.part t) hS.held hpart hP.mem.1 hpos
      (fun _ hb ↦ List.mem_append_left _ hb) (hx.ok t ht) (hx.off t ht)
    refine (names_all hp he hl hrh hbcmp hdk hgs hgp hfree (wit := x.wit) (strs := [])
      (hx.rh.mono fun _ hd ↦ hd.1.1) (hx.wok.mono fun _ hd ↦ hd.1.1) hN hMr hbr hS hst.emp hst.ent (by omega) (by omega)
      hG h71 hA2).mono fun st3 h3 ↦ h3.imp_left ?_
    rintro ⟨H', ss', ps', tm', gl, g3, hS3, hE3, hI, hG3, h72, hA3⟩
    have hP3 : PIds c g0 (mixG g g3) _ _ (x.ph t) (x.part t) g3 st3.data := hA3.p
    have hk : ∀ j < 72, j ≠ 67 → j < 56 ∨ 65 < j → g3 j = g j := fun j h1 h2 h3 ↦
      (hP3.hdr.keep j h1 h2).trans (mixG_off h3)
    have hsb : hsBlk (x.part t).1.length (g3 72) = [(g2 72, 4 * (x.part t).1.length)] := by
      rw [h72]
      exact hsBlk_pos hpos _
    refine ⟨H', ss', ps', tm', hsv, gl, mixG g g3, g3, ?_, hst.next ht hE3 hI.ent fun strs ↦ ?_, hI.len, fun s hs ↦ ?_,
      by omega, hG3,
      hH.of (hP3.hdr.prnt.trans (by rw [mixG_off (.inr (by decide)), hH.g67, prV_succ])) fun j h1 h2 h3 _ ↦
        hk j (by omega) h3 (.inr (by omega)),
      (hk 55 (by decide) (by decide) (.inl (by decide))).trans hP.part, ile, ilt, ?_⟩
    · rw [hsb, h72]
      exact hS3
    · -- the renaming does not look at the entries
      obtain ⟨strs', hm⟩ := hI.mod
      rw [List.take_length] at hm
      exact rename_strs (x.part t).1 hm strs
    · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hs
      obtain ⟨y, -, hy⟩ := hI.gid q hq
      exact Nat.lt_trans ((hS3.ok.map _ _).mp hy).1 hS3.ok.lt32
    · rw [h72]
      exact hA3

/-! ## The ids (800 to 849) -/

/-- **A part's ids** pushed, its ids' and global ids' buffers freed. -/
theorem part_ids (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hfree : FreeSpec c.rt c.S) (hx : PartsH c g0 x)
    (ht : t < x.T) (hA : At800 k c D g0 x t st) :
    Eventually (step1 Host.exe) (AtDone k c D c849 g0 x (t + 1) fun g ↦ g 55 = x.sp + BitVec.ofNat 64 (56 * t)) st := by
  obtain ⟨H, ss, ps, tm, hsv, gl, g2, g, hS, hst, hgl, hglt, hn32, hG, hH, h55, ile, ilt, hA⟩ := hA
  have hP : PIds c g0 g2 _ _ (x.ph t) (x.part t) g st.data := hA.p
  have hroom := hst.room
  rw [List.length_append, List.length_map] at hroom
  have hcap := hx.cap
  obtain ⟨σ1, hrt⟩ := hP.rt
  generalize hgpe : g 72 = gp at hS hP hrt
  -- the blocks: `hint_streams`' apart from the others
  have nd := hS.nd
  have hnd2 : (hsBlk x.K x.hp ++ (hsBlk (x.part t).1.length gp ++ (H.blocks ++ ((x.ph t).ids.block 4 ++
      (RemBlk x.ph x.T (t + 1) ++ x.E0))))).Nodup := by
    refine (List.perm_iff_count.mpr fun a ↦ ?_ : List.Perm _ _).nodup_iff.mp nd
    simp only [PCx.E, List.count_append]
    omega
  have hB : ∀ X ∈ hsBlk (x.part t).1.length gp ++ (H.blocks ++ ((x.ph t).ids.block 4 ++
      (RemBlk x.ph x.T (t + 1) ++ x.E0))), X ∈ hsBlk (x.part t).1.length gp ++ (H.blocks ++ ((x.ph t).ids.block 4 ++
      (RemBlk x.ph x.T (t + 1) ++ x.E))) := fun X hX ↦ by
    simp only [PCx.E, List.mem_append] at hX ⊢
    tauto
  -- everything but `hint_streams`
  let G : DataMem → Prop := fun d ↦ ((PartsM x.G0 x.sp x.ph x.part x.pn x.T (t + 1) d ∧
    IdsAt d (x.ph t).ids.ptr (x.part t).2.1) ∧ IdsAt d gp gl) ∧ StrAt c d H ss ps
  have hipB : (x.part t).2.1 ≠ [] → ((x.ph t).ids.ptr, 4 * (x.ph t).ids.cap.toNat) ∈ (x.ph t).ids.block 4 := fun h0 ↦ by
    rw [vec_block (n := (x.part t).2.1.length) (List.length_pos_iff.mpr h0) ile]
    exact List.mem_singleton_self _
  have hgB : (x.part t).1.length ≠ 0 → (gp, 4 * (x.part t).1.length) ∈ hsBlk (x.part t).1.length gp := mem_hsBlk
  have hGh : HeldM c (hsBlk (x.part t).1.length gp ++ (H.blocks ++ ((x.ph t).ids.block 4 ++
      (RemBlk x.ph x.T (t + 1) ++ x.E0)))) G :=
    held_and (held_and (held_and (partsM_held (hx.held.mono fun X hX ↦ by simp only [List.mem_append]; tauto)
        (fun _ ↦ by have := hx.slots (by omega); simp only [List.mem_append]; tauto)
        (fun X hX ↦ by simp only [List.mem_append]; tauto) hx.ok)
      (idsAt_held (n := (x.ph t).ids.cap.toNat) (fun h0 ↦ by have := hipB h0; simp only [List.mem_append]; tauto) ile))
      (idsAt_held (n := (x.part t).1.length) (fun h0 ↦ List.mem_append_left _ (hgB fun e ↦ h0
        (List.length_eq_zero_iff.mp (hgl.trans e)))) (Nat.le_of_eq hgl)))
      ((strAt_held (bl0 := (x.ph t).ids.block 4 ++ (RemBlk x.ph x.T (t + 1) ++ x.E0)) hS.ok).mono fun X hX ↦
        List.mem_append_right _ hX)
  let M : Nat → DataMem → Prop := fun j ↦ MIds G x.hp (hsv ++ ((x.part t).2.1.take j).map (gidOf gl))
  have hM0 : HeldM c (hsBlk (x.part t).1.length gp ++ (H.blocks ++ ((x.ph t).ids.block 4 ++
      (RemBlk x.ph x.T (t + 1) ++ x.E)))) (M 0) := by
    refine held_and (hGh.mono hB) (idsAt_held (n := x.K) (fun h0 ↦ ?_) (by
      rw [List.take_zero, List.map_nil, List.append_nil]
      omega))
    rw [List.take_zero, List.map_nil, List.append_nil] at h0
    have := mem_hsBlk (K := x.K) (p := x.hp) (fun hK ↦ h0 (List.length_eq_zero_iff.mp (by omega)))
    simp only [PCx.E, List.mem_append]
    tauto
  have hIds : (x.part t).2.1.length ≠ 0 → IdsH c (hsBlk (x.part t).1.length gp ++ (H.blocks ++ ((x.ph t).ids.block 4 ++
      (RemBlk x.ph x.T (t + 1) ++ x.E)))) (x.ph t).ids.ptr gp x.hp (x.part t).2.1.length (x.part t).1.length hsv.length
      (x.ph t).ids.cap.toNat x.K (fun j ↦ (x.part t).2.1.getD j 0) (fun j ↦ gidOf gl ((x.part t).2.1.getD j 0)) M :=
    fun h0 ↦ by
      have hK : x.K ≠ 0 := by omega
      have hh := mem_hsBlk (p := x.hp) hK
      have hhb : (x.hp, 4 * x.K) ∈ hsBlk (x.part t).1.length gp ++ (H.blocks ++ ((x.ph t).ids.block 4 ++
          (RemBlk x.ph x.T (t + 1) ++ x.E))) := by
        simp only [PCx.E, List.mem_append]
        tauto
      refine ids_H (by have := hipB fun e ↦ h0 (List.length_eq_zero_iff.mpr e); simp only [List.mem_append]; tauto) ile
        (fun h1 ↦ List.mem_append_left _ (hgB h1)) hhb (by omega) (by omega) hn32 hGh hB (hrt.handed _ hhb).2.1
        (fun a ha ↦ held_off_blk he hrt hhb hB (fun hY ↦ (List.nodup_append.mp hnd2).2.2 _ hh _ hY rfl) ha)
        (hx.ids t ht) hgl hglt fun d hd ↦ ⟨hd.1.1.2, hd.1.2⟩
  have hPA : PAft c g0 (hsBlk (x.part t).1.length gp ++ (H.blocks ++ ((x.ph t).ids.block 4 ++
      (RemBlk x.ph x.T (t + 1) ++ x.E)))) (M 0) g st.data := by
    have h0 := hP.toPAft
    rw [hgpe] at h0
    refine h0.perm (fun _ ↦ Iff.rfl) fun d hd ↦ ?_
    show MIds G x.hp _ d
    rw [List.take_zero, List.map_nil, List.append_nil]
    exact ⟨⟨⟨⟨⟨hd.1.1.1.1.1, hd.1.1.1.2⟩, hd.1.1.2⟩, hd.1.2⟩, hd.2⟩, hd.1.1.1.1.2⟩
  refine (ids_all hp he hl hM0 hcap (by omega) hIds hH.g66 hH.g69 hH.g70 hgpe hP.len hP.hdr.iPtr hP.hdr.iLen hA
    hPA).bind fun st1 ⟨g3, hA1⟩ ↦ ?_
  have hP1 : PIdsE c g0 g _ _ _ g3 st1.data := hA1.p
  -- the streams' state with the part done
  have hS2 : StrA c (RemBlk x.ph x.T (t + 1) ++ x.E) (x.Mem (t + 1) (hsv ++ (x.part t).2.1.map (gidOf gl))) H ss ps
      tm :=
    ⟨hS.ok, nd.sublist (((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)).append_left _),
      hx.mem_held (by rw [List.length_append, List.length_map]; omega) fun _ hX ↦ hX⟩
  have hMm : ∀ d, M (x.part t).2.1.length d → StrM c (x.Mem (t + 1) (hsv ++ (x.part t).2.1.map (gidOf gl))) H ss ps d :=
    fun d hd ↦ by
      have hd' : MIds G x.hp (hsv ++ ((x.part t).2.1.take (x.part t).2.1.length).map (gidOf gl)) d := hd
      rw [List.take_length] at hd'
      exact ⟨⟨⟨hd'.1.1.1.1.1, hd'.2⟩, hd'.1.1.1.1.2⟩, hd'.1.2⟩
  have hMl : HeldM c (hsBlk (x.part t).1.length gp ++ (H.blocks ++ ((x.ph t).ids.block 4 ++
      (RemBlk x.ph x.T (t + 1) ++ x.E)))) (M (x.part t).2.1.length) := by
    by_cases h0 : (x.part t).2.1.length = 0
    · rw [h0]
      exact hM0
    · exact (hIds h0).held _
  have p1 : (hsBlk (x.part t).1.length gp ++ (H.blocks ++ ((x.ph t).ids.block 4 ++
      (RemBlk x.ph x.T (t + 1) ++ x.E)))).Perm ((x.ph t).ids.block 4 ++ (hsBlk (x.part t).1.length gp ++
        (H.blocks ++ (RemBlk x.ph x.T (t + 1) ++ x.E)))) := List.perm_iff_count.mpr fun a ↦ by
    simp only [List.count_append]
    omega
  have nd1 : ((x.ph t).ids.block 4 ++ (hsBlk (x.part t).1.length gp ++
      (H.blocks ++ (RemBlk x.ph x.T (t + 1) ++ x.E)))).Nodup := by
    refine (List.perm_iff_count.mpr fun a ↦ ?_ : List.Perm _ _).nodup_iff.mp nd
    simp only [List.count_append]
    omega
  have k1 := hP1.keep
  -- 835: the part's ids' buffer
  refine (c835_step hp he hl hfree (v := (x.ph t).ids)
    (bl := hsBlk (x.part t).1.length gp ++ (H.blocks ++ (RemBlk x.ph x.T (t + 1) ++ x.E)))
    ((k1 87 (by decide)).trans hP.hdr.iCap) ((k1 88 (by decide)).trans hP.hdr.iPtr)
    (fun b hb hb' ↦ (List.nodup_append.mp nd1).2.2 b hb b hb' rfl) (hMl.mono fun _ hY ↦ p1.mem_iff.mp hY)
    (hS2.heldM.mono fun _ hY ↦ List.mem_append_right _ hY) hMm hA1
    (hP1.toPAft.perm (fun b ↦ p1.symm.mem_iff) fun _ hd ↦ hd)).bind fun st2 ⟨g4, k2, hA2⟩ ↦ ?_
  have h72 : g4 72 = gp := (k2 72).trans ((k1 72 (by decide)).trans hgpe)
  -- 841: the global ids' buffer
  refine (c841_step (g0 := g0) hp he hl hfree (n := (x.part t).1.length)
    (bl := H.blocks ++ (RemBlk x.ph x.T (t + 1) ++ x.E)) (M' := StrM c _ H ss ps)
    ((k2 85).trans ((k1 85 (by decide)).trans hP.hdr.nLen)) (by omega)
    (by rw [h72]; exact fun b hb hb' ↦ (List.nodup_append.mp (List.nodup_append.mp nd1).2.1).2.2 b hb b hb' rfl)
    (by rw [h72]; exact hS2.heldM.mono fun _ hY ↦ List.mem_append_right _ hY) hS2.heldM (fun _ hd ↦ hd) hA2
    (by rw [h72]; exact hA2.p)).mono fun st3 ⟨g5, k3, h66, hA3⟩ ↦ ?_
  have hk : ∀ j < 110, j ≠ 66 → g5 j = g j := fun j h1 h2 ↦ (k3 j h2).trans ((k2 j).trans (k1 j h1))
  exact ⟨H, ss, ps, tm, _, g5, hS2, hst, hG.of fun q _ hq ↦ hk q (by omega) (by omega),
    ⟨by
      rw [h66, k2 112, hP1.len, List.length_append, List.length_map], (hk 69 (by decide) (by decide)).trans hH.g69,
      (hk 70 (by decide) (by decide)).trans hH.g70, (hk 67 (by decide) (by decide)).trans hH.g67⟩,
    (hk 55 (by decide) (by decide)).trans h55, hA3⟩

/-! ## The next part (849 to 492 or 925) -/

/-- **The last part, or the next one.** -/
theorem part_next (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hx : PartsH c g0 x) (ht : t < x.T)
    (hA : AtDone k c D c849 g0 x (t + 1) (fun g ↦ g 55 = x.sp + BitVec.ofNat 64 (56 * t)) st) :
    Eventually (step1 Host.exe) (fun st' ↦ (t + 1 = x.T ∧ AtDone k c D c925 g0 x x.T (fun _ ↦ True) st') ∨
      (t + 1 < x.T ∧ At492 k c D g0 x (t + 1) st')) st := by
  obtain ⟨H, ss, ps, tm, hsv, g, hS, hst, hG, hH, h55, hA⟩ := hA
  have hP : PAft c g0 _ _ g st.data := hA.p
  refine (c849_step hp he hl ht (by rw [hx.sp]; exact h55) hx.cnt (by
    rw [hx.sp]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (hx.slots (by omega)))))
    hS.heldM hA hP).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨hT, g1, k1, -, hA1⟩ | ⟨hT, g1, k1, h117, hA1⟩
  · refine .done _ (.inl ⟨hT, ?_⟩)
    rw [← hT]
    exact ⟨H, ss, ps, tm, hsv, g1, hS, hst, hG.of fun q _ hq ↦ k1 q (by omega),
      hH.of ((k1 67 (by decide)).trans hH.g67) fun j _ h2 _ _ ↦ k1 j (by omega),
      trivial, hA1⟩
  · have hpart : ∀ d, x.Mem (t + 1) hsv d → PartF d (x.sp + BitVec.ofNat 64 (56 * (t + 1))) (x.ph (t + 1))
        (x.part (t + 1)) (x.pn (t + 1)) := fun d hd ↦ hd.2 _ (Nat.le_refl _) hT
    have hlt := (hpart _ hP.mem.1).at'.2.1
    refine (c852_step hp he (a := x.sp + BitVec.ofNat 64 (56 * (t + 1))) (by rw [h117, hx.sp]) hS.heldM
      (cap := (x.ph (t + 1)).names.cap.toNat) (fun d hd ↦ (hpart d hd.1).at'.1.1) (by omega) hA1 hA1.p).mono
      fun st2 ⟨g2, k2, _, h71, hA2⟩ ↦ .inr ⟨hT, H, ss, ps, tm, hsv, g2, hS, hst, ?_, ?_, ?_, hA2⟩
    · exact hG.of fun q h1 hq ↦ (k2 q (by omega) (by omega) (by omega)).trans (k1 q (by omega))
    · exact hH.of (((k2 67 (by decide) (by decide) (by decide)).trans (k1 67 (by decide))).trans hH.g67)
        fun j h1 h2 _ h68 ↦ (k2 j (by omega) h68 (by omega)).trans (k1 j (by omega))
    · rw [h71, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The loop -/

/-- **The parts from `t` on**: every one in the streams, at the slots' drop (925), or an allocation failure. -/
theorem parts_loop (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hrh : StrRehashSpec c.rt c.S)
    (hbcmp : BcmpSpec c.S) (hdk : DfKept) (hgs : GrowOneSpecForAlloc blockGrowOneSym 40 8 c.rt c.S)
    (hgp : GrowOneSpecForAlloc usizeGrowOneSym 8 8 c.rt c.S) (hfree : FreeSpec c.rt c.S) (hmal : MallocSpec c.rt c.S)
    (hx : PartsH c g0 x) : ∀ (r t : Nat) (st : MachineState), t < x.T → x.T ≤ t + r → At492 k c D g0 x t st →
      Eventually (step1 Host.exe) (fun st' ↦ AtDone k c D c925 g0 x x.T (fun _ ↦ True) st' ∨
        AtAllocFailure st') st := by
  intro r
  induction r with
  | zero => exact fun t st h1 h2 _ ↦ absurd h1 (by omega)
  | succ r ih =>
    exact fun t st h1 h2 hA ↦ (part_names hp he hl hrh hbcmp hdk hgs hgp hfree hmal hx h1 hA).bind fun st1 h3 ↦
      h3.elim (fun h3 ↦ (part_ids hp he hl hfree hx h1 h3).bind fun st2 h4 ↦ (part_next hp he hl hx h1 h4).bind
        fun st3 h5 ↦ h5.elim (fun h5 ↦ .done _ (.inl h5.2)) fun ⟨h6, h5⟩ ↦ ih (t + 1) st3 h6 (by omega) h5)
        fun h3 ↦ .done _ (.inr h3)

#guard_axioms part_names
#guard_axioms part_ids
#guard_axioms parts_loop

end

end ProverX64V3Clmul.Execute.ExecOnce
