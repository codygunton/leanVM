module

public import ProverAsm.Runtime.X64.Spawn.DropKit

/-!
# The held blocks of a drop function

A drop function frees some of the blocks that it takes and gives the others back, with some words changed. This module follows the words of a
block that it still holds: through a walk (`word_left`) and through a call that takes other blocks (`Fn.call_blk`). `Body.wins_of`: whole blocks
as the windows of a walk. `Fn.pushed`: a register that the entry's walk pushed.
-/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo

public section

variable [Kraken.Labels] {rt : Runtime} {S F S' j : Nat} {σ0 σ σ' : RtState} {take ws rs wins L L' R tk gv : List Blk}
  {m0 m m1 m2 : MachineData} {vars : Nat → BitVec 64} {ret a : BitVec 64} {o n N v : Nat} {G W : BitVec 64 → Prop} {Sy : SState}

/-- The held blocks are pairwise apart. -/
theorem _root_.ProverAsm.Runtime.Topo.Body.apart (hB : Body rt σ0 take W R m0 σ L m) :
    L.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
  obtain ⟨K, hK⟩ := hB.live
  have hd : σ.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := hB.at_.2.1.2.1
  exact (List.pairwise_append.1 ((hK.pairwise_iff fun h ↦ Or.symm h).1 hd)).1

/-- **Whole blocks as the windows of a walk.** -/
theorem _root_.ProverAsm.Runtime.Topo.Body.wins_of (hB : Body rt σ0 take W R m0 σ L m) (hs : wins.Sublist L) : Wins L wins := by
  refine ⟨fun w hw ↦ ?_, hB.apart.sublist hs⟩
  have h1 := hB.at_.2.1.2.2 _ (hB.mem_live (hs.subset hw))
  exact ⟨h1.2.1, h1.2.2.2.2.1, fun i hi ↦ ⟨w, hs.subset hw, inRange_at h1.2.1 hi⟩⟩

/-- **A word of a region that a walk does not write.** -/
theorem word_left {env : Env} (hm : Match env Sy m) {r : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + n ≤ sz) (hw : ∀ i < n, findWrite r (o + i) Sy.mem = none) (hv : WordAt env.mem0 (b + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n v := hv.of_agree fun i hi ↦ by
  rw [NativeRustcX64.Sym.addr_add, hm.mem r b sz hb (o + i) (by omega), memByte, hw i hi]

/-- **A word of a block that the function still holds, through a call** that takes other blocks and does not write the word. The callee's
entry has RSP `j` bytes below the function's. -/
theorem Fn.call_blk (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m1)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hr : rspOf m1 = rspOf m0 - BitVec.ofNat 64 j) (hj : j + S' ≤ S) (hL : L.Perm (tk ++ L'))
    (hb : (a, N) ∈ L') (ho : o + n ≤ N) (hG : ∀ p, G p → ¬ InRange (a + BitVec.ofNat 64 o) n p)
    (hw : WordAt m1.dmem (a + BitVec.ofNat 64 o) n v) : WordAt m2.dmem (a + BitVec.ofNat 64 o) n v := by
  have hc := hB.blk h.pre h.take_off hr hj (hL.mem_iff.mpr (List.mem_append_right _ hb))
  refine e.word (hB.rtPre h.pre h.take_off hr hj) (callerBytes_part hc ho)
    (fun i hi hg ↦ hG _ hg (inRange_at (part_nw hc.2.1 ho) hi)) (fun i hi ⟨b, hbt, hp⟩ ↦ ?_) hw
  have h1 := (List.pairwise_append.1 ((hL.pairwise_iff fun h ↦ Or.symm h).1 hB.apart)).2.2 b hbt _ hb
  have h2 := (hB.at_.2.1.2.2 _ (hB.mem_live (hL.mem_iff.mpr (List.mem_append_left _ hbt)))).2.1
  exact not_inRange_of_apart h2 hc.2.1 h1 hp (part_in hc.2.1 ho hi)

/-- **A register that the entry's walk pushed.** -/
theorem pushed (hm : Match (env F ws wins rs m0 vars ret m0) Sy m1) (r : Reg64) (ho : o + 8 ≤ F + 8)
    (hw : ∀ i < 8, findWrite 0 (o + i) Sy.mem = some (.reg r, i)) :
    WordAt m1.dmem (frm F m0 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat :=
  word_written hm (r := 0) (b := frm F m0) (sz := F + 8) rfl ho (v := .reg r) hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))

end

end ProverAsm.Runtime.Spawn
