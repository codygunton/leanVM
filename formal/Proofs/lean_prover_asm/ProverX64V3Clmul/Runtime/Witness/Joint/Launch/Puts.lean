import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Give
import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.PlanWords
import ProverAsm.Heavy

/-!
# Bytes written in whole blocks and objects of a call

- `blocksAt_nodup`: the blocks that the library gives out one after the other are each once in the list;
- **`puts`**: in a call of `segments::run`, bytes written in blocks that it holds and in its `Mem`, its `Run` and its steps' `Vec`: each region has its bytes, and the call goes on.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top

theorem nexts_cons {h n : Nat} {ns : List Nat} : nexts h (n :: ns) = nexts (bumpNext h n) ns := rfl

theorem blocksAt_cons {h n : Nat} {ns : List Nat} : blocksAt h (n :: ns) = (BitVec.ofNat 64 (h + 16), n) :: blocksAt (bumpNext h n) ns := rfl

theorem nexts_append : ∀ (ns ms : List Nat) (h : Nat), nexts h (ns ++ ms) = nexts (nexts h ns) ms
  | [], _, _ => rfl
  | _ :: ns, ms, _ => nexts_append ns ms _

theorem blocksAt_append : ∀ (ns ms : List Nat) (h : Nat), blocksAt h (ns ++ ms) = blocksAt h ns ++ blocksAt (nexts h ns) ms
  | [], _, _ => rfl
  | _ :: ns, ms, _ => congrArg (List.cons _) (blocksAt_append ns ms _)

theorem blocksAt_lt : ∀ (ns : List Nat) (h : Nat), nexts h ns ≤ 0x1fffff00 → ∀ b ∈ blocksAt h ns, h + 16 ≤ b.1.toNat
  | [], _, _, _, hb => by cases hb
  | n :: ns, h, hn, b, hb => by
    have h1 := le_nexts ns (bumpNext h n)
    have h2 : h + 16 + n ≤ bumpNext h n := by unfold bumpNext; omega
    have h3 : nexts (bumpNext h n) ns ≤ 0x1fffff00 := hn
    rcases List.mem_cons.1 hb with rfl | hb
    · show h + 16 ≤ (BitVec.ofNat 64 (h + 16)).toNat
      rw [BitVec.toNat_ofNat]
      omega
    · have := blocksAt_lt ns _ h3 b hb
      omega

theorem blocksAt_nodup : ∀ (ns : List Nat) (h : Nat), (∀ n ∈ ns, 0 < n) → nexts h ns ≤ 0x1fffff00 → (blocksAt h ns).Nodup
  | [], _, _, _ => List.nodup_nil
  | n :: ns, h, h0, hn => by
    have h1 := le_nexts ns (bumpNext h n)
    have h3 : nexts (bumpNext h n) ns ≤ 0x1fffff00 := hn
    have hp := h0 n (List.mem_cons_self ..)
    have h2 : h + 16 + n ≤ bumpNext h n := by unfold bumpNext; omega
    refine List.nodup_cons.2 ⟨fun hb ↦ ?_, blocksAt_nodup ns _ (fun n hn ↦ h0 n (List.mem_cons_of_mem _ hn)) h3⟩
    have := blocksAt_lt ns _ h3 _ hb
    dsimp only at this
    rw [BitVec.toNat_ofNat] at this
    omega

/-- The place of the bytes. -/
abbrev reg (e : Put) : Region := (e.1, e.2.1)

section
variable [Host] {c : SegRun.Top.Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem} {lb lo : List Put}

/-- **Bytes in the call's blocks and in its three objects.** -/
theorem puts (so : Sofar c σ lv tb d) (hL : Layout c) (hd : (objRegions c).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) (h1 : ∀ e ∈ lb, reg e ∈ lv) (h2 : (lb.map reg).Nodup)
    (h3 : lo.map reg = (objRegions c).tail) :
    Sofar c σ lv tb (putAll d (lb ++ lo)) ∧ (∀ e ∈ lb ++ lo, Has (putAll d (lb ++ lo)) e) ∧ SameOutside d (putAll d (lb ++ lo)) (InRegions (objRegions c ++ lv)) ∧ Kept d (putAll d (lb ++ lo)) := by
  have o1 : ∀ e ∈ lo, reg e ∈ objRegions c := fun e he ↦ List.mem_of_mem_tail (h3 ▸ List.mem_map_of_mem he)
  have l1 : ∀ e ∈ lb, reg e ∈ σ.live := fun e he ↦ so.live_of_lv (h1 e he)
  have nw : ∀ e ∈ lb ++ lo, NoWrap e.1 e.2.1 := fun e he ↦ (List.mem_append.1 he).elim (fun h ↦ (so.apart.2.2 _ (l1 e h)).2.1) fun h ↦ hL.objs_noWrap _ (o1 e h)
  have le : ∀ e ∈ lb ++ lo, e.2.1 ≤ 2 ^ 64 := fun e he ↦ by
    have := nw e he
    unfold NoWrap at this
    omega
  have hp : (lb ++ lo).Pairwise (fun a b ↦ ∀ q, InRange a.1 a.2.1 q → ¬ InRange b.1 b.2.1 q) := by
    refine List.pairwise_append.2 ⟨?_, ?_, fun a ha b hb q hq hq' ↦ ProverAsm.Runtime.not_inRange_both (so.objsLive _ (o1 b hb) _ (l1 a ha)) (nw b (List.mem_append_right _ hb)) (nw a (List.mem_append_left _ ha)) hq' hq⟩
    · exact (List.pairwise_map.1 h2).imp_of_mem fun ha hb hne q hq hq' ↦ hne (ProverX64V3Clmul.Pool.FinishCall.live_eq so.apart (l1 _ ha) (l1 _ hb) hq hq')
    · have ht : (lo.map reg).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := h3 ▸ hd.sublist (List.tail_sublist _)
      exact (List.pairwise_map.1 ht).imp_of_mem fun ha hb hne q hq hq' ↦ ProverAsm.Runtime.not_inRange_both hne (nw _ (List.mem_append_right _ ha)) (nw _ (List.mem_append_right _ hb)) hq hq'
  have hs : SameOutside d (putAll d (lb ++ lo)) (InRegions (objRegions c ++ lv)) := fun q hq ↦ putAll_out _ _ fun e he ↦
    ⟨le e he, fun hin ↦ hq ⟨reg e, (List.mem_append.1 he).elim (fun h ↦ List.mem_append_right _ (h1 e h)) fun h ↦ List.mem_append_left _ (o1 e h), hin⟩⟩
  exact ⟨so.write (fun _ h ↦ .inr h) hs (putAll_kept _ _), fun e he i hi ↦ putAll_in _ _ nw hp e he i hi, hs, putAll_kept _ _⟩

end

#guard_axioms puts

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
