module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Body
import ProverAsm.Heavy

/-!
# `Round::pass`'s claim closures: the environment's regions and words (x86-64)

`Cx.Ok.fixR`: a region that the job reads, and its words in the claim's memory. Then each object of the closures' pointer chain (`PassEnv`): its region and its words.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Pass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off at0)

@[expose] public section

/-- **A region that the claim only reads**, with the words `ws` (offset and value) in each memory of the claim. -/
def FixR [Kraken.Labels] (x : Cx) (a : BitVec 64) (n : Nat) (ws : List (Nat × Nat)) : Prop :=
  ∀ p, Rg x p (.fix, a, n) ∧ ∀ l d, Mem x p l d → AllOf (fun w ↦ WordAt d (a + BitVec.ofNat 64 w.1) 8 w.2) ws

end

public section
variable [Kraken.Labels] {x : Cx} {WInv : DataMem → Prop} (hx : x.Ok WInv)
include hx

theorem Cx.Ok.fixR {a : BitVec 64} {n : Nat} {ws : List (Nat × Nat)} (hn : 0 < n) (hw : NoWrap a n) (hr : ∀ q, InRange a n q → PassRd x.E x.R x.WRd q)
    (ho : ∀ w ∈ ws, w.1 + 8 ≤ n) (h : AllOf (fun w ↦ WordAt x.e (a + BitVec.ofNat 64 w.1) 8 w.2) ws) : FixR x a n ws := fun p ↦ by
  have rd : ∀ i < n, PassRd x.E x.R x.WRd (a + BitVec.ofNat 64 i) := fun i hi ↦ hr _ (LibcWitness.inRange_ofNat hi (by unfold NoWrap at hw; omega))
  refine ⟨rdR hn hw rd, fun l d hm ↦ ?_⟩
  have : ∀ w ∈ ws, WordAt d (a + BitVec.ofNat 64 w.1) 8 w.2 := fun w hw' ↦ hm.rd hx (mem_of_allOf h hw') fun i hi ↦ by
    rw [add_off]; exact rd _ (by have := ho w hw'; omega)
  clear h ho
  induction ws with
  | nil => trivial
  | cons w ws ih => exact ⟨this w List.mem_cons_self, ih fun w' h ↦ this w' (List.mem_cons_of_mem _ h)⟩

theorem Cx.Ok.envR : FixR x x.E.env 16 [(0, x.E.view.toNat), (8, x.E.run.toNat)] :=
  hx.fixR (by decide) hx.inp.noWrap.1 (fun _ h ↦ .inl h) (by simp) ⟨at0 hx.inp.env.1, hx.inp.env.2, trivial⟩

theorem Cx.Ok.viewR : FixR x x.E.view 24 [(0, x.L.slots.toNat), (8, 1), (16, x.M.T)] :=
  hx.fixR (by decide) hx.inp.noWrap.2.1 (fun _ h ↦ .inr (.inl h)) (by simp) ⟨at0 hx.inp.view.1, hx.inp.view.2.1, hx.inp.view.2.2, trivial⟩

theorem Cx.Ok.runR : FixR x x.E.run 24 [(0, x.E.initS.toNat), (16, x.E.fold.toNat)] :=
  hx.fixR (by decide) hx.inp.noWrap.2.2.1 (fun _ h ↦ .inr (.inr (.inl h))) (by simp) ⟨at0 hx.inp.run.1, hx.inp.run.2, trivial⟩

theorem Cx.Ok.initR : FixR x x.E.initS 16 [(0, x.E.scratch.toNat), (8, x.E.groupI.toNat)] :=
  hx.fixR (by decide) hx.inp.noWrap.2.2.2.1 (fun _ h ↦ .inr (.inr (.inr (.inl h)))) (by simp) ⟨at0 hx.inp.initS.1, hx.inp.initS.2, trivial⟩

theorem Cx.Ok.groupIR : FixR x x.E.groupI 8 [(0, x.M.group)] :=
  hx.fixR (by decide) hx.inp.noWrap.2.2.2.2.1 (fun _ h ↦ .inr (.inr (.inr (.inr (.inl h))))) (by simp) ⟨at0 hx.inp.counts.2.2.1, trivial⟩

/-- The words of `pass`' task closure. -/
theorem Cx.Ok.foldR : FixR x x.E.fold 80 [(0, x.E.tasksP.toNat), (8, x.E.liveP.toNat), (16, x.E.groupF.toNat), (24, x.E.write.toNat), (32, x.E.pads.toNat), (40, x.E.nPads),
    (48, x.R.rd.toNat), (56, x.E.eqV.toNat), (64, x.E.groupsP.toNat), (72, x.E.dstP.toNat)] :=
  hx.fixR (by decide) hx.inp.noWrap.2.2.2.2.2.1 (fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inl h)))))) (by simp) (by
    have f := hx.inp.fold
    exact ⟨f 0 (by decide), f 1 (by decide), f 2 (by decide), f 3 (by decide), f 4 (by decide), f 5 (by decide), f 6 (by decide), f 7 (by decide), f 8 (by decide), f 9 (by decide),
      trivial⟩)

theorem Cx.Ok.tasksR : FixR x x.E.tasksP 8 [(0, x.M.tasks)] :=
  hx.fixR (by decide) hx.inp.noWrap.2.2.2.2.2.2.1 (fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))) (by simp) ⟨at0 hx.inp.counts.1, trivial⟩

theorem Cx.Ok.liveR : FixR x x.E.liveP 8 [(0, x.M.live)] :=
  hx.fixR (by decide) hx.inp.noWrap.2.2.2.2.2.2.2.1 (fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))) (by simp) ⟨at0 hx.inp.counts.2.1, trivial⟩

theorem Cx.Ok.groupFR : FixR x x.E.groupF 8 [(0, x.M.group)] :=
  hx.fixR (by decide) hx.inp.noWrap.2.2.2.2.2.2.2.2.1 (fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))) (by simp)
    ⟨at0 hx.inp.counts.2.2.2.1, trivial⟩

theorem Cx.Ok.eqVR : FixR x x.E.eqV 24 [(8, x.E.eqs.toNat), (16, x.E.nEq)] :=
  hx.fixR (by decide) hx.inp.noWrap.2.2.2.2.2.2.2.2.2.1 (fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))) (by simp)
    ⟨hx.inp.eqV.1, hx.inp.eqV.2, trivial⟩

theorem Cx.Ok.groupsR : FixR x x.E.groupsP 8 [(0, x.M.groups)] :=
  hx.fixR (by decide) hx.inp.noWrap.2.2.2.2.2.2.2.2.2.2.1 (fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))) (by simp)
    ⟨at0 hx.inp.counts.2.2.2.2.1, trivial⟩

theorem Cx.Ok.dstR : FixR x x.E.dstP 8 [(0, x.L.dst.toNat)] :=
  hx.fixR (by decide) hx.inp.noWrap.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))))
    (by simp) ⟨at0 hx.inp.counts.2.2.2.2.2, trivial⟩

end

end ProverX64V3Clmul.KeccakGkr.Layer.Pass
