module

public import ProverAsm.Bus.X64.Products.Round.Vert.FoldCall
public import ProverAsm.Bus.X64.Products.Slots.Sum
public import ProverAsm.Bus.X64.Products.Slots.Confined
import ProverAsm.Bus.X64.Products.Slots.Tramp.VFoldJob
import ProverAsm.Heavy

/-!
# The vertical fold on more threads: what the claims leave

`claims_done`: after the job's claims, from empty slots, the slots hold the tasks' messages in parts, and each task's groups are written.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Build
open ProverAsm.Model.Gkr LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The environment of the job: its view at 672, its closures at 2448, their environment at 2128, and `T` slots of 384 bytes at `s`. -/
def foldView (m0 : MachineData) (s : BitVec 64) (T : Nat) : SlotView := ⟨gf m0 1680, gf m0 672, gf m0 2448, gf m0 2128, s, T, 384, 12⟩

/-- The write of the groups of the task `i`. -/
abbrev taskW (ls : Fin 3 → Layer) (c : E) (q : Nat → Buf) (i : Nat) (d : DataMem) : DataMem :=
  (vfoldGroups (inps ls) i).foldl (fun d j ↦ putBytes d (vfoldOut (dstF q) j).1 (VFold.groupEnc.enc (Vertical.foldGroup (inps ls) (Vertical.splat c) j.1 j.2))) d

/-- **All `N` tasks are done**: the slots at `s` hold their messages, in parts, and their groups are written. -/
structure SlotsDone (m0 : MachineData) (ls : Fin 3 → Layer) (c : E) (eq : SplitEq) (q : Nat → Buf) (s : BitVec 64) (T N : Nat) (d : DataMem) : Prop where
  tags : TagsOk (foldView m0 s T) d
  sums : ∀ w < 36, xorAll (slotWord (foldView m0 s T) d w) (List.range T) = xorAll (fun i ↦ accW (flatV ls c eq i) w) (List.range N)
  groups : ∀ i < N, Wrote ls c q d i

end

public section

theorem _root_.ProverAsm.Runtime.Tiles.cover {T n : Nat} : ∀ {cs : List Claim} {a : Nat}, Tiles T a n cs → ∀ i, a ≤ i → i < n → ∃ c ∈ cs, c.start ≤ i ∧ i < c.stop
  | [], a, h, i, h1, h2 => by have h : n ≤ a := h; omega
  | k :: ks, a, ⟨h1, _, _, _, h5⟩, i, h6, h7 => by
    by_cases hi : i < k.stop
    · exact ⟨k, List.mem_cons_self, by omega, hi⟩
    · obtain ⟨c, hc, h⟩ := h5.cover i (by omega) h7
      exact ⟨c, List.mem_cons_of_mem _ hc, h⟩

/-- **A byte of the task `i`, after a range of tasks** whose regions are apart. -/
theorem foldl_one {out : Nat → DataMem → DataMem} {outW : Nat → BitVec 64 → Prop} (h : OutLocal out outW) {p : BitVec 64} {i : Nat} (hi : outW i p) (e : DataMem) :
    ∀ (l : List Nat) (d : DataMem), l.Nodup → i ∈ l → (∀ j ∈ l, j ≠ i → ¬ outW j p) → (l.foldl (fun d i ↦ out i d) d).get? p = (out i e).get? p
  | [], _, _, hm, _ => nomatch hm
  | j :: l, d, hn, hm, ho => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
    rw [List.foldl_cons]
    by_cases hj : j = i
    · subst hj
      have rest : ∀ (l' : List Nat) (d' : DataMem), (∀ j' ∈ l', ¬ outW j' p) → (l'.foldl (fun d i ↦ out i d) d').get? p = d'.get? p := by
        intro l'
        induction l' with
        | nil => exact fun _ _ ↦ rfl
        | cons a l' ih => exact fun d' h' ↦ (ih _ fun j' hj' ↦ h' j' (.tail _ hj')).trans (h.same a d' p (h' a (.head _)))
      exact (rest l _ fun j' hj' ↦ ho j' (.tail _ hj') fun e ↦ n1 (e ▸ hj')).trans (h.fixed j d e p hi)
    · exact foldl_one h hi e l _ n2 ((List.mem_cons.mp hm).resolve_left (Ne.symm hj)) fun j' hj' ↦ ho j' (.tail _ hj')

/-- The groups of a task, once it wrote them. -/
theorem wrote_task {ls : Fin 3 → Layer} {c : E} {q : Nat → Buf} (hnw : ∀ t : Fin 3, NoWrap (dstF q t) (1536 * Vertical.nOutOf (inps ls) t)) {i : Nat} {d d' : DataMem} (h : ∀ p, InRegions (taskO ls q i) p → d'.get? p = (taskW ls c q i d).get? p) : Wrote ls c q d' i := by
  let a : Fin 3 × Nat → BitVec 64 := fun j ↦ (vfoldOut (dstF q) j).1
  let bs : Fin 3 × Nat → List UInt8 := fun j ↦ VFold.groupEnc.enc (Vertical.foldGroup (inps ls) (Vertical.splat c) j.1 j.2)
  have hb : ∀ j, (bs j).length ≤ 2 ^ 64 := fun j ↦ by simp only [bs, VFold.groupEnc.length]; omega
  have hap : (vfoldGroups (inps ls) i).Pairwise fun j j' ↦ ∀ q, InRange (a j) (bs j).length q → ¬ InRange (a j') (bs j').length q :=
    (Tramp.vfoldGroups_pairwise (inps ls) i).imp_of_mem fun {j j'} hj hj' ⟨he, hlt⟩ p hp ↦ by
      simp only [a, bs, VFold.groupEnc.length, vfoldOut] at hp ⊢
      rw [← he]
      have h1 := Tramp.vfoldGroups_lt hj
      have h2 := Tramp.vfoldGroups_lt hj'
      rw [← he] at h2
      exact apart_off (hnw j.1) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2) (by omega) hp
  intro j hj n hn
  have hn' : n < (bs j).length := hn
  have hlen : (bs j).length = 1536 := VFold.groupEnc.length _
  have hin : InRange (a j) (bs j).length (a j + BitVec.ofNat 64 n) := inRange_lt' hn'
  have e1 := putAll_get hb (vfoldGroups (inps ls) i) d hap j hj hin
  have e2 : (a j + BitVec.ofNat 64 n - a j).toNat = n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  rw [e2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn', Option.getD_some] at e1
  exact (h _ ⟨_, List.mem_map.mpr ⟨j, hj, rfl⟩, by rw [hlen] at hin; exact hin⟩).trans e1

set_option maxHeartbeats 800000 in
/-- **After the job's claims**, from empty slots. -/
theorem claims_done {m0 : MachineData} {ls : Fin 3 → Layer} {c : E} {eq : SplitEq} {q : Nat → Buf} {s : BitVec 64} {T N : Nat} {cs : List Claim} {d d' : DataMem} (hw : s.toNat + 384 * T < 2 ^ 64) (hnw : ∀ t : Fin 3, NoWrap (dstF q t) (1536 * Vertical.nOutOf (inps ls) t))
    (hok : OutsOk (foldView m0 s T) N (vfoldW (inps ls) (dstF q)) (flatV ls c eq) (taskW ls c q) (taskO ls q) (fun i d ↦ Wrote ls c q d i)) (hsp : OutsSplit N (taskO ls q)) (hW : ∀ p, vfoldW (inps ls) (dstF q) p → ¬ (foldView m0 s T).Slots p)
    (hc : Tiles T 0 N cs) (h0 : ∀ w < T, WordAt d (off s (384 * w)) 8 0)
    (hd : ∀ x, (foldView m0 s T).Slots x ∨ vfoldW (inps ls) (dstF q) x → d'.get? x = (runClaims (slotJobEff (foldView m0 s T) (flatV ls c eq) (taskW ls c q)) cs d).get? x) : SlotsDone m0 ls c eq q s T N d' := by
  have hst : 8 + 24 * (foldView m0 s T).k ≤ (foldView m0 s T).stride := (by decide : 8 + 24 * 12 ≤ 384)
  have t0 : TagsOk (foldView m0 s T) d := fun w hw' ↦ .inl (h0 w hw').2
  have cl : ∀ c ∈ cs, ClaimOf T N c := hc.claimOf
  obtain ⟨t1, k1⟩ := slots_sum (y := foldView m0 s T) hst hw (flatV_len ls c eq) hc (Nat.zero_le _) t0
  have sl : ∀ {w : Nat}, w < T → ∀ x, InRange ((foldView m0 s T).slot w) (8 + 24 * 12) x → d'.get? x = (runClaims (slotJobEff (foldView m0 s T) (flatV ls c eq) fun _ d ↦ d) cs d).get? x := fun {w} hw' x hx ↦ by
    rw [hd x (.inl (SlotView.slotB_in (y := foldView m0 s T) hst hw' hx)), runClaims_slot (y := foldView m0 s T) hst hw hok hW hw' cs d d cl (fun _ _ ↦ rfl) x hx]
    exact (runClaims_slot (y := foldView m0 s T) hst hw (outsOk_none (foldView m0 s T) N (fun _ ↦ False) _ (flatV_len ls c eq)) (fun _ h ↦ h.elim) hw' cs d d cl (fun _ _ ↦ rfl) x hx).symm
  refine ⟨fun w hw' ↦ ?_, fun w hw12 ↦ ?_, fun i hi ↦ ?_⟩
  · rw [wordOf_congr fun i hi ↦ sl hw' _ (inRange_lt' (by omega))]
    exact t1 w hw'
  · rw [xorAll_congr fun w' hw' ↦ show slotWord (foldView m0 s T) d' w w' = slotWord (foldView m0 s T) (runClaims (slotJobEff (foldView m0 s T) (flatV ls c eq) fun _ d ↦ d) cs d) w w' by
      rw [slotWord, slotWord, SlotView.vals_congr fun p hp ↦ sl (List.mem_range.mp hw') p hp]]
    refine (k1 w hw12).trans ?_
    rw [xorAll_zero (f := slotWord (foldView m0 s T) d w) fun w' hw' ↦ ?_]
    · rw [List.range_eq_range']
      exact BitVec.zero_xor
    · have e : wordOf d ((foldView m0 s T).slot w') 8 = 0 := (h0 w' (List.mem_range.mp hw')).2
      rw [slotWord, accW_vals _ _ _ (show w < 3 * 12 from hw12), e]
      rfl
  · obtain ⟨b, hb, b1, b2⟩ := hc.cover i (Nat.zero_le _) hi
    refine wrote_task hnw (d := d) fun p hp ↦ ?_
    rw [hd p (.inr (hok.inW i hi p hp)), runClaims_outs (y := foldView m0 s T) hst hw hok hW hsp d cs d cl hc.pairwise b hb p ⟨i, b1, b2, hp⟩, loopEff]
    exact foldl_one hok.loc hp d _ d List.nodup_range' (by rw [List.mem_range'_1]; omega) fun j hj hne hx ↦ hsp j (by have := (cl b hb).2.1; rw [List.mem_range'_1] at hj; omega) i hi hne p hx hp

end

#guard_axioms claims_done

end ProverAsm.Bus.X64.Products.Vert
