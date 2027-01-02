module

public import ProverX64V3Clmul.Pool.Leaves.Site
public import ProverAsm.Model.Bus.Leaves.Filled
import ProverAsm.Heavy

/-!
# What the leaves' dispatch writes

`build_leaves`' tasks start from levels with no slot written. A slot that is written after all of them was written by one of them, which writes the same value from any such levels (`task_written`). So the memory after
the tasks' writes holds the levels after the parallel pass (`slots_written`).
-/

namespace ProverAsm.Bus.X64.Balance.Leaves

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverAsm.Model.Bus.Leaves ProverAsm.Contract.Bus.BalanceCallees ProverX64V3Clmul.Pool.Leaves

public section

theorem eBytes_length (x : E) : x.toBytes.length = 24 := by simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

/-- A step of the fold changed the slot that the fold changed. -/
theorem foldl_changed {α : Type} (f : Levels → α → Levels) {l s i : Nat} :
    ∀ (ts : List α) (lv : Levels), ((ts.foldl f lv).get l s)[i]? ≠ (lv.get l s)[i]? → ∃ t ∈ ts, ∃ lv', ((f lv' t).get l s)[i]? ≠ (lv'.get l s)[i]?
  | [], _, h => absurd rfl h
  | t :: ts, lv, h => by
    by_cases he : ((ts.foldl f (f lv t)).get l s)[i]? = ((f lv t).get l s)[i]?
    · exact ⟨t, List.mem_cons_self, lv, fun h' ↦ h (he.trans h')⟩
    · obtain ⟨t', ht', r⟩ := foldl_changed f ts (f lv t) he
      exact ⟨t', List.mem_cons_of_mem _ ht', r⟩

variable {blocks : List LeafBlock} {lens : Nat → Nat} {cols : Array (Array K)}

/-- The target of slot `i` of level `l` of side `s`. -/
private abbrev goal (blocks : List LeafBlock) (cols : Array (Array K)) (l s i : Nat) : E :=
  match l with
  | 0 => target blocks cols s i
  | 1 => F4 (target blocks cols) s i
  | _ => F16 (target blocks cols) s i

private theorem upd_goal {lv lv' : Levels} (h : LUpd (target blocks cols) lv lv') (l s i : Nat) : (lv'.get l s)[i]? = (lv.get l s)[i]? ∨ (lv'.get l s)[i]? = some (some (goal blocks cols l s i)) := by
  rcases l with _ | _ | l
  · exact (h.1 s).2 i
  · exact (h.2.1 s).2 i
  · exact (h.2.2 s).2 i

private theorem done_goal {lv : Levels} {b : LeafBlock} {z0 len l i : Nat} (hl : l < 3) (h : ChunkDone (target blocks cols) z0 len b lv)
    (h1 : (b.offset + z0) / scale l ≤ i) (h2 : i < (b.offset + z0) / scale l + len / scale l) (hs : i < (lv.get l b.side).size) : (lv.get l b.side)[i]? = some (some (goal blocks cols l b.side i)) := by
  obtain ⟨d0, d1, d2⟩ := h
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl
  · simp only [scale, Nat.div_one] at h1 h2
    have := d0 (i - (b.offset + z0)) (by omega)
    rw [show b.offset + z0 + (i - (b.offset + z0)) = i by omega] at this
    exact this hs
  · simp only [scale] at h1 h2
    have := d1 (i - (b.offset + z0) / 4) (by omega)
    rw [show (b.offset + z0) / 4 + (i - (b.offset + z0) / 4) = i by omega] at this
    exact this hs
  · simp only [scale] at h1 h2
    have := d2 (i - (b.offset + z0) / 16) (by omega)
    rw [show (b.offset + z0) / 16 + (i - (b.offset + z0) / 16) = i by omega] at this
    exact this hs

/-- **A slot that the tasks write is written by one of them, from fresh levels too.** -/
theorem task_written (ht : Tiling blocks lens) {lv0 : Levels} {l s i : Nat} {v : E} (hl : l < 3) (h0 : (lv0.get l s)[i]? ≠ some (some v)) (h : ((afterTasks blocks cols lv0).get l s)[i]? = some (some v)) :
    ∃ t, ∃ hlt : t < (tasks (shapes blocks) ((shapes blocks).map (group blocks))).length,
      ((runTask cols ((shapes blocks).map (group blocks)) (noLevels lens) (tasks (shapes blocks) ((shapes blocks).map (group blocks)))[t]).get l s)[i]? = some (some v) := by
  obtain ⟨t, htm, lv', hne⟩ := foldl_changed (l := l) (s := s) (i := i) (runTask cols ((shapes blocks).map (group blocks))) _ lv0 (fun he ↦ h0 (he ▸ h))
  have hv : some (some v) = some (some (goal blocks cols l s i)) := by
    have := upd_goal (tasks_cover (cols := cols) ht lv0).1 l s i
    rw [h] at this
    exact this.resolve_left fun he ↦ h0 he.symm
  obtain ⟨blk, hb, hs, z0, hz, hw⟩ := (runTask_get cols _ lv' t l s i).resolve_left hne
  obtain ⟨a, ha, hp, hk, ⟨hg', -⟩, -, -, h16, hl16, hin⟩ := task_chunk htm hb hz
  have hfit := tasksFit ht
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem htm
  have hfit := hfit n hn blk hb z0 hz
  have ho16 : 16 ∣ blk.offset := by
    rw [hp.2.1]
    exact (pow_dvd_pow 2 hk).trans (ht.aligned a ha)
  obtain ⟨-, hlt⟩ := point_in hl (Nat.dvd_add ho16 h16) hl16 hw
  have hsz : i < ((noLevels lens).get l s).size := by
    rw [size_noLevels lens hl, ← hs]
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;> simp only [scale] at hlt <;> omega
  refine ⟨n, hn, ?_⟩
  obtain ⟨g, hg, j, hj, he⟩ := mem_tasks htm
  generalize (tasks (shapes blocks) ((shapes blocks).map (group blocks)))[n] = t at *
  subst he
  have hgr : ((shapes blocks).map (group blocks)).getD g [] = group blocks (shapes blocks)[g] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hg]; rfl
  simp only at hb hz hw hlt hfit
  rw [hgr] at hb
  obtain ⟨b, hbs, hbp⟩ := mem_group hb
  have hd0 := (runTask_spec (cols := cols) ht hg (i := j) hj (noLevels lens) rfl).2
  generalize taskRows (group blocks (shapes blocks)[g]).length (shapes blocks)[g].1 = R at hz hw hlt hfit hd0 ⊢
  rw [show R * j + R - R * j = R by omega] at hz hw
  obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hz
  have hd := hd0 k hk b hbs
  rw [← hs, hbp.1, hv]
  rw [← hs, hbp.1]
  exact done_goal hl hd (by rw [← hbp.2.1]; exact hw.1) (by rw [← hbp.2.1]; exact hw.2) (by rw [size_runTask, ← hbp.1, hs]; exact hsz)

/-- A written slot's byte. -/
theorem slotByte_at {base : BitVec 64} {xs : Array (Option E)} {i j : Nat} {v : E} (hn : 24 * xs.size ≤ 2 ^ 64) (h : xs[i]? = some (some v)) (hj : j < 24) :
    slotByte base xs (base + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) = some (eByte v j) := by
  have hi : i < xs.size := by
    by_contra hx
    rw [Array.getElem?_eq_none (by omega)] at h
    cases h
  have e : (base + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j - base).toNat = 24 * i + j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold slotByte
  rw [e, ite_t (by omega), show (24 * i + j) / 24 = i by omega, show (24 * i + j) % 24 = j by omega, List.getD_eq_getElem?_getD, Array.getElem?_toList, h]
  rfl

/-- The buffers of the levels are apart. -/
private theorem one_buffer {y : LeavesJob} (hf : LevelsFit y)
    (hap : ∀ l < 3, ∀ s < 3, ∀ l' < 3, ∀ s' < 3, (l, s) ≠ (l', s') → Apart (y.bases l s) (24 * y.levelLen l s) (y.bases l' s') (24 * y.levelLen l' s')) {l s l' s' : Nat} {p : BitVec 64} (hl : l < 3) (hs : s < 3)
    (hl' : l' < 3) (hs' : s' < 3) (h : (p - y.bases l s).toNat < 24 * y.levelLen l s) (h' : (p - y.bases l' s').toNat < 24 * y.levelLen l' s') : l = l' ∧ s = s' := by
  by_contra hne
  have := hap l hl s hs l' hl' s' hs' fun e ↦ hne (by cases e; exact ⟨rfl, rfl⟩)
  have e1 := (inRange_iff (hf l hl s hs)).mp h
  have e2 := (inRange_iff (hf l' hl' s' hs')).mp h'
  unfold Apart at this
  omega

/-- **The bytes of a slot after all tasks**: those of the value that a task writes there. -/
theorem slots_written {y : LeavesJob} (hf : LevelsFit y) (ha : LeavesTasksApart y)
    (hap : ∀ l < 3, ∀ s < 3, ∀ l' < 3, ∀ s' < 3, (l, s) ≠ (l', s') → Apart (y.bases l s) (24 * y.levelLen l s) (y.bases l' s') (24 * y.levelLen l' s')) {l s i t : Nat} {v : E} (hl : l < 3) (hs : s < 3)
    (hlt : t < y.tasks.length) (h : ((runTask (y.cols.map List.toArray).toArray y.groups (noLevels y.lens) y.tasks[t]).get l s)[i]? = some (some v)) (d : DataMem) :
    (∀ j < 24, y.Out (y.bases l s + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j)) ∧
      BytesAt (loopEff (leavesTask y) ⟨0, y.tasks.length, 0⟩ d) (y.bases l s + BitVec.ofNat 64 (24 * i)) v.toBytes := by
  have hlv : taskLv y t = runTask (y.cols.map List.toArray).toArray y.groups (noLevels y.lens) y.tasks[t] := by
    rw [taskLv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [← hlv] at h
  have hn := hf.size t l hl s hs
  have hw : ∀ j < 24, slotByte (y.bases l s) ((taskLv y t).get l s) (y.bases l s + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) = some (eByte v j) := fun j hj ↦ slotByte_at hn h hj
  have hT : ∀ j < 24, taskW y t (y.bases l s + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) := fun j hj ↦ ⟨l, hl, s, hs, by rw [hw j hj]; exact Option.some_ne_none _⟩
  refine ⟨fun j hj ↦ taskW_out (hT j hj), fun j hj ↦ ?_⟩
  have hj : j < 24 := by rwa [eBytes_length] at hj
  generalize hp : y.bases l s + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j = p at *
  have hwp : slotByte (y.bases l s) ((taskLv y t).get l s) p = some (eByte v j) := hp ▸ hw j hj
  have hTp : taskW y t p := hp ▸ hT j hj
  have only : ∀ t', taskW y t' p → t' = t := fun t' h' ↦ by
    by_contra hne
    obtain ⟨l1, hl1, s1, hs1, hb1, v1, hv1⟩ := taskW_buf h'
    obtain ⟨hb, v2, hv2⟩ := slotByte_some hwp
    rw [size_taskLv y t hl] at hb
    obtain ⟨rfl, rfl⟩ := one_buffer hf hap hl hs hl1 hs1 hb hb1
    have hlt' := taskW_lt h'
    rw [taskLv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some] at hv1
    rw [hlv] at hv2
    exact ha t' t hlt' hlt hne hl hv1 hv2
  have key : ∀ (ts : List Nat) (d : DataMem), t ∈ ts → (ts.foldl (fun d t ↦ leavesTask y t d) d).get? p = some (eByte v j) := by
    intro ts
    induction ts with
    | nil => exact fun _ h ↦ absurd h List.not_mem_nil
    | cons t' ts ih =>
      intro d hm
      rw [List.foldl_cons]
      by_cases hm' : t ∈ ts
      · exact ih _ hm'
      · obtain rfl := (List.mem_cons.mp hm).resolve_right hm'
        rw [foldl_out hf ts _ fun t' ht' h' ↦ hm' (only t' h' ▸ ht'), get?_leavesTask hf]
        have hmem : slotByte (y.bases l s) ((taskLv y t).get l s) p ∈ lvSlots y.bases (taskLv y t) p := mem_lvSlots.mpr ⟨l, hl, s, hs, rfl⟩
        have hothers : ∀ a ∈ lvSlots y.bases (taskLv y t) p, a = none ∨ a = some (eByte v j) := fun a ha' ↦ by
          obtain ⟨l1, hl1, s1, hs1, rfl⟩ := mem_lvSlots.mp ha'
          cases he : slotByte (y.bases l1 s1) ((taskLv y t).get l1 s1) p with
          | none => exact .inl rfl
          | some x =>
            obtain ⟨b1, -⟩ := slotByte_some he
            obtain ⟨b2, -⟩ := slotByte_some hwp
            rw [size_taskLv y t hl1] at b1
            rw [size_taskLv y t hl] at b2
            obtain ⟨rfl, rfl⟩ := one_buffer hf hap hl hs hl1 hs1 b2 b1
            rw [hwp] at he
            exact .inr he.symm
        rw [hwp] at hmem
        generalize lvSlots y.bases (taskLv y t) p = L at hmem hothers
        induction L with
        | nil => exact absurd hmem List.not_mem_nil
        | cons a L ih' =>
          rw [List.foldr_cons]
          rcases hothers a List.mem_cons_self with rfl | rfl
          · rw [Option.none_or]
            exact ih' ((List.mem_cons.mp hmem).resolve_left fun h ↦ Option.some_ne_none _ h) fun b hb ↦ hothers b (List.mem_cons_of_mem _ hb)
          · rfl
  unfold loopEff
  rw [key _ _ (mem_claim.mpr ⟨Nat.zero_le _, hlt⟩), eByte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [eBytes_length]; exact hj)]
  rfl

end

#guard_axioms task_written
#guard_axioms slots_written

end ProverAsm.Bus.X64.Balance.Leaves
