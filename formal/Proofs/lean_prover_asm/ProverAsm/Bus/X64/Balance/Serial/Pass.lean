module

public import ProverAsm.Bus.X64.Balance.Serial.Kit
public import ProverAsm.Bus.X64.Balance.Serial.Mdl
import ProverAsm.Bus.X64.Balance.Leaves.Stretch
import ProverAsm.Bus.X64.Balance.LeafChk
import ProverAsm.Heavy

/-!
# The state inside the serial pass of `build_leaves` (x86-64)

`Pass … v m`: all that the cuts after the dispatch have, with the levels `v`, and the frame's words that the pass keeps. `Pass.keep`: across a step that leaves it. `Pass.set`: across a step that writes one level.
-/

namespace ProverAsm.Bus.X64.Balance.Serial

open LeanVM.Parameters
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Leaves (LeafBlock Levels)
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Contract.Bus.Callees (SlotsAt)

@[expose] public section

/-- **The blocks that are held in the pass.** -/
def ownS (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) : List (BitVec 64 × Nat) :=
  c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels1 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts)

/-- The block of level `k` of side `l`. -/
def levB (c : Call) (V : Lev) (s : BusState) (k l : Nat) : BitVec 64 × Nat := (V k l, 24 * levCap (levels1 c.a s) k l)

/-- The levels `v` with `x` as level `k` of side `l`. -/
def put (v : Levels) (k l : Nat) (x : Array (Option E)) : Levels :=
  ⟨fun l' ↦ if k = 0 ∧ l' = l then x else v.values l', fun l' ↦ if k = 1 ∧ l' = l then x else v.fours l', fun l' ↦ if k = 2 ∧ l' = l then x else v.sixteens l'⟩

/-- What the pass writes in the frame: the words at `8`, `16`, `104`, `192` and `608`. -/
def passL : List (Nat × Nat) := [(8, 24), (104, 112), (192, 200), (608, 616)]

/-- **The state inside the pass**, with the levels `v`. The words at `160` and `168` are the scalar `1`'s first two. -/
structure Pass [Kraken.Labels] (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (v : Levels) (m : MachineData) : Prop where
  base : Base c F s sp σ' lines (B.blocks c.a s ++ levBlocks V (levels1 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts) m
  blocks : BlocksOk c s B m
  levels : LevelsOk c V v m
  size : ∀ k < 3, ∀ l < 3, (levelAt v k l).size = (levelAt (levels1 c.a s) k l).size
  groups : GroupsOk c G (shapesM c.a s) (groupsM c.a s) m
  tasks : TasksOk c ts (tasksM c.a s) m
  nBlocks : FW c m 32 (lbsOf c.a s).length
  stop : FW c m 64 (off B.buf.1 (88 * (lbsOf c.a s).length)).toNat
  bytes : FW c m 224 (88 * (lbsOf c.a s).length)
  first : FW c m 232 B.buf.1.toNat
  one : FW c m 160 1 ∧ FW c m 168 0

end

public section

theorem levelAt_put {v : Levels} {k l k' l' : Nat} {x : Array (Option E)} (hk : k < 3) (hk' : k' < 3) : levelAt (put v k l x) k' l' = if k' = k ∧ l' = l then x else levelAt v k' l' := by
  have a : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have b : k' = 0 ∨ k' = 1 ∨ k' = 2 := by omega
  rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;> simp [levelAt, put]

theorem flat_ne {α : Type} {n : Nat} {f : Nat → List α} (h : ((List.range n).flatMap f).Nodup) {i j : Nat} (hi : i < n) (hj : j < n) (hne : i ≠ j) {x : α} (hx : x ∈ f i) : x ∉ f j := fun hy ↦ by
  have h2 := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp h).2
  have key : ∀ {i j}, i < j → j < n → x ∈ f i → x ∉ f j := fun {i j} hl hn h1 h3 ↦ by
    have := h2 i j (by simp; omega) (by simpa using hn) hl
    simp only [List.getElem_range, Function.onFun] at this
    exact this h1 h3
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact key hl hj hx hy
  · exact key hl hi hy hx

section
variable {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {k l k' l' : Nat}

theorem cap_pos (hk : k < 3) : 0 < levCap (levels1 c.a s) k l := by
  have h := (level_size c.a s hk l).2
  rw [← levels1_size] at h
  unfold levCap
  omega

theorem size_cap : (levelAt (levels1 c.a s) k l).size ≤ levCap (levels1 c.a s) k l := by unfold levCap; omega

theorem levB_vb (hk : k < 3) : vb 24 (V k l, levCap (levels1 c.a s) k l) = [levB c V s k l] := by
  unfold vb levB
  rw [ite_eq_right (Nat.ne_of_gt (cap_pos hk))]

theorem levB_lev (hk : k < 3) (hl : l < 3) : levB c V s k l ∈ levBlocks V (levels1 c.a s) :=
  List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, by rw [levB_vb hk]; exact List.mem_singleton_self _⟩⟩

theorem levB_own (hk : k < 3) (hl : l < 3) : levB c V s k l ∈ ownS c F B V G ts s := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (levB_lev hk hl))))

theorem B_own {x : BitVec 64 × Nat} (hx : x ∈ B.blocks c.a s) : x ∈ ownS c F B V G ts s := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))

/-- **A block of no level is not a level's.** -/
theorem rest_ne (hn : (ownS c F B V G ts s).Nodup) (hk : k < 3) (hl : l < 3) {x : BitVec 64 × Nat} (hx : x ∈ c.a.ps.heap.blocks ++ F.blocks c.a ∨ x ∈ B.blocks c.a s ∨ x ∈ G.blocks (groupsM c.a s) ∨ x ∈ vb 24 ts) : x ≠ levB c V s k l := fun e ↦ by
  have hv := levB_lev (c := c) (V := V) (s := s) hk hl
  rw [← e] at hv
  obtain ⟨-, n2, n3⟩ := List.nodup_append.mp hn
  obtain ⟨n4, -, n5⟩ := List.nodup_append.mp n2
  obtain ⟨n6, -, n7⟩ := List.nodup_append.mp n4
  obtain ⟨-, -, n8⟩ := List.nodup_append.mp n6
  rcases hx with hx | hx | hx | hx
  · exact n3 x hx x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hv))) rfl
  · exact n8 x hx x hv rfl
  · exact n7 x (List.mem_append_right _ hv) x hx rfl
  · exact n5 x (List.mem_append_left _ (List.mem_append_right _ hv)) x hx rfl

/-- Two levels have two blocks. -/
theorem lev_ne (hn : (ownS c F B V G ts s).Nodup) (hk : k < 3) (hl : l < 3) (hk' : k' < 3) (hl' : l' < 3) (hne : (k', l') ≠ (k, l)) : levB c V s k' l' ≠ levB c V s k l := fun e ↦ by
  have h : (levBlocks V (levels1 c.a s)).Nodup := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hn).2.1).1).1).2.1
  have mem : ∀ {k l}, k < 3 → l < 3 → levB c V s k l ∈ (List.range 3).flatMap fun l ↦ vb 24 (V k l, levCap (levels1 c.a s) k l) := fun hk hl ↦
    List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hl, by rw [levB_vb hk]; exact List.mem_singleton_self _⟩
  by_cases h1 : k' = k
  · subst h1
    have h2 := (List.nodup_flatMap.mp h).1 k' (List.mem_range.mpr hk)
    refine flat_ne h2 hl' hl (fun h3 ↦ hne (by rw [h3])) (x := levB c V s k' l') (by rw [levB_vb hk]; exact List.mem_singleton_self _) ?_
    rw [levB_vb hk, e]
    exact List.mem_singleton_self _
  · exact flat_ne h hk' hk h1 (mem hk' hl') (e ▸ mem hk hl)

end

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' σ'' : RtState} {lines : Nat → BitVec 64 × Nat} {v : Levels} {m m' : MachineData} {k l : Nat} {x : Array (Option E)}

theorem Pass.nodup (h : Pass c F B V G ts s sp σ' lines v m) : (ownS c F B V G ts s).Nodup := own_nodup h.base.body.call

/-- **Across a step that writes level `k` of side `l` and nothing else of the state.** -/
theorem Pass.set (hE : AtEntry c) (h : Pass c F B V G ts s sp σ' lines v m) (hb' : Body c σ'' lines (ownS c F B V G ts s) 0 m') (hk : k < 3) (hl : l < 3) (hx : x.size = (levelAt v k l).size)
    (hs : Stay c passL (psRegion c :: (ownS c F B V G ts s).filter (· ≠ levB c V s k l)) m m') (hx' : SlotsAt m'.dmem (V k l) x) : Pass c F B V G ts s sp σ'' lines (put v k l x) m' := by
  have hn := h.nodup
  have rd : ∀ {b}, b ∈ c.a.ps.heap.blocks ++ F.blocks c.a ∨ b ∈ B.blocks c.a s ∨ b ∈ G.blocks (groupsM c.a s) ∨ b ∈ vb 24 ts → b ∈ psRegion c :: (ownS c F B V G ts s).filter (· ≠ levB c V s k l) := fun {b} hb ↦ by
    refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨?_, decide_eq_true (rest_ne hn hk hl hb)⟩)
    rcases hb with hb | hb | hb | hb
    · exact List.mem_append_left _ hb
    · exact B_own hb
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hb))
    · exact List.mem_append_right _ (List.mem_append_right _ hb)
  refine ⟨base_keep hE h.base hb' hs (by decide) List.mem_cons_self fun b hb ↦ rd (.inl hb), blocksOk_keep hE h.base.body hb' h.blocks hs (by decide) fun b hb ↦ rd (.inr (.inl hb)), fun k' hk' l' hl' ↦ ?_, fun k' hk' l' hl' ↦ ?_,
    groupsOk_keep h.groups hs (by decide) fun b hb ↦ rd (.inr (.inr (.inl hb))), tasksOk_keep h.tasks hs (by decide) fun b hb ↦ rd (.inr (.inr (.inr hb))), hs.fw h.nBlocks (by decide) (by omega), hs.fw h.stop (by decide) (by omega),
    hs.fw h.bytes (by decide) (by omega), hs.fw h.first (by decide) (by omega), hs.fw h.one.1 (by decide) (by omega), hs.fw h.one.2 (by decide) (by omega)⟩
  · obtain ⟨g1, g2⟩ := h.levels k' hk' l' hl'
    have ho : 736 ≤ levOff k' ∧ levOff k' ≤ 976 := by unfold levOff; split <;> omega
    have hz : (levelAt (put v k l x) k' l').size = (levelAt v k' l').size := by
      rw [levelAt_put hk hk']
      split
      · rename_i e; rw [e.1, e.2, hx]
      · rfl
    have hc : levCap (put v k l x) k' l' = levCap v k' l' := by unfold levCap; rw [hz]
    refine ⟨?_, ?_⟩
    · rw [hc, hz]
      refine g1.keep (hs.eqs (o := levOff k' + 24 * l') (n := 24) ?_ (by omega))
      simp only [clear, passL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
      omega
    · rw [levelAt_put hk hk']
      split
      · rename_i e; rw [e.1, e.2]; exact hx'
      · rename_i e
        refine slotsAt_keep g2 (hs.held (.inr ⟨levB c V s k' l', ?_, rfl, Nat.mul_le_mul_left _ (by rw [h.size k' hk' l' hl']; exact size_cap)⟩))
        exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨levB_own hk' hl', decide_eq_true (lev_ne hn hk hl hk' hl' fun e' ↦ e (by simpa using e'))⟩)
  · rw [levelAt_put hk hk']
    split
    · rename_i e; rw [e.1, e.2, hx]; exact h.size k hk l hl
    · exact h.size k' hk' l' hl'

omit [Host] in
theorem put_self (hk : k < 3) : put v k l (levelAt v k l) = v := by
  have a : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  obtain ⟨v0, v1, v2⟩ := v
  unfold put
  congr 1 <;> funext l' <;> split <;> rename_i e <;> first | rfl | (rw [e.1, e.2]; rfl)

/-- **Across a step that leaves the state.** -/
theorem Pass.keep (hE : AtEntry c) (h : Pass c F B V G ts s sp σ' lines v m) (hb' : Body c σ'' lines (ownS c F B V G ts s) 0 m') (hs : Stay c passL (psRegion c :: ownS c F B V G ts s) m m') : Pass c F B V G ts s sp σ'' lines v m' := by
  have := h.set hE hb' (k := 0) (l := 0) (by decide) (by decide) (x := levelAt v 0 0) rfl ⟨hs.fr, fun b hb ↦ hs.own b ?_⟩ (slotsAt_keep (h.levels 0 (by decide) 0 (by decide)).2
    (hs.held (.inr ⟨levB c V s 0 0, List.mem_cons_of_mem _ (levB_own (by decide) (by decide)), rfl, Nat.mul_le_mul_left _ (by rw [h.size 0 (by decide) 0 (by decide)]; exact size_cap)⟩)))
  · rwa [put_self (by decide)] at this
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.mp hb).1

/-- A level's header. -/
theorem Pass.lev (h : Pass c F B V G ts s sp σ' lines v m) (hk : k < 3) (hl : l < 3) : FW c m (levOff k + 24 * l + 8) (V k l).toNat ∧ FW c m (levOff k + 24 * l + 16) (levelAt (levels1 c.a s) k l).size := by
  obtain ⟨⟨⟨cp, -, e1, e2, -⟩, -⟩, -⟩ := h.levels k hk l hl
  rw [bf_off] at e1 e2
  rw [← h.size k hk l hl]
  exact ⟨ProverAsm.Bus.X64.wordAt_of_usizeAt e1, ProverAsm.Bus.X64.wordAt_of_usizeAt e2⟩

end

#guard_axioms Pass.set
#guard_axioms Pass.keep

end

end ProverAsm.Bus.X64.Balance.Serial
