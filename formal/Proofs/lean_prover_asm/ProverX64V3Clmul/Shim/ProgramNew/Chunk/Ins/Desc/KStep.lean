module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.KWalk
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Loop

/-!
# The descent's start: `KStep`

From `K` with a root node, the descent at the root (`DC L`, `L` the root's entries).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Model.End
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {r : Run}

/-- **The map's facts mid-insert** from the loop's, the map not empty. -/
theorem pbase_of_ploop {cj w : Nat} {ns : List FNode} {g : Nat → BitVec 64} {d : MachineData}
    (h : PLoop rt r cj w ns g d) (hlo : loW cj < w) (hlen : (g 71).toNat + 1 ≤ w - loW cj)
    (hvo : VecsOk ns (w - 1 - loW cj)) (h69 : g 69 ≠ 0) :
    PBase rt r cj w ns [] g d ∧ Links ns (g 69) (g 70).toNat ∧ entries ns = (g 71).toNat ∧
      (∀ m ∈ ns, m.At d.dmem) := by
  obtain ⟨hb, hcj, h67, h72, -, hhi, h74, hmap, -, -⟩ := h
  rcases hmap with ⟨h0, -, -⟩ | ⟨hl, hat, he⟩
  · exact absurd h0 h69
  · exact ⟨⟨by rw [List.append_nil]; exact hb, hcj, h67, h72, hlo, hhi, h74, hlen, hvo⟩, hl, he, hat⟩

end

section
variable [Host] {rt : Runtime} {S : Nat}

/-- **`K` to the descent at the root.** -/
theorem kStep (hS : fsz ≤ S) : KStep rt S := by
  intro r hr cj w g st hA
  obtain ⟨⟨ns, hP, hlo, hlen1, hvo⟩, h69⟩ := hA.p
  obtain ⟨hB, hl, he, hat⟩ := pbase_of_ploop hP hlo hlen1 hvo h69
  obtain ⟨n, hn, hna, hnh, -⟩ := hl.hroot
  have hrt := hP.1.2.2.2.2.2.2.2.2.2.2.2
  have hsz : 368 ≤ n.size := by unfold FNode.size; split <;> omega
  refine At2.walk hr.1 hA (cuts := dcuts) (jt := jt) wK ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the root `0`: not here
    have hc1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 69) (g 69)) (BitVec.ofNat 64 0) =
      true := hc.1
    rw [Chunk.and64, Chunk.eq64] at hc1
    exact absurd (by simpa using hc1) h69
  · refine .done _ (.inr ⟨n.vals.length, _, hA.next (B := DC n.vals.length) hm hpc (σ := σKD)
      (p := 11) (lim := [(0, 0, fsz)]) (ok_KD _) ?_ nofun nofun
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (cov_KD _) h))
        .inr) ?_⟩)
    · refine Coll.fresh_blk hr.2 hS hA baseOk_K (B := DC n.vals.length) rfl (show 11 ∈ [11] from List.mem_singleton_self _)
        (fun j hj => ?_) hrt (mem_nb_flat (node_mem_flat hn)) (x := (n.a, n.size)) (o := 0) (n := 368) (by simp only; omega) (by decide)
        ?_ (hm.kept_ro hA.wf)
      · interval_cases j <;> rfl
      · show some (g 69, 368) = _
        rw [← hna, BitVec.add_zero]
    · have hP' := Chunk.ploop_leaf hr hS hA rfl hm (.inl rfl) ww_K1 hP
      obtain ⟨hB', hl', he', hat'⟩ := pbase_of_ploop
        (Chunk.ploop_ghosts (g' := gOf σKD (K.envAt r.k g st.data)) (g := g)
          (fun j hj => Coll.gOf_none (by
            simp only [Chunk.loopGhosts, blkGhosts, List.cons_append, List.nil_append,
              List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl <;> rfl)) hP')
        hlo hlen1 hvo h69
      exact ⟨ns, n, hB', hl', he', hat', hn, hna, hnh, rfl⟩

end

end

#guard_axioms kStep

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
