module

public import ProverAsm.Runtime.X64.Topology.IoEnv
public import ProverAsm.Runtime.X64.Topology.Read.IoState

/-!
# The read functions' ranges, from the image facts

The proofs of `Read/ProbeRef.lean`, `Read/ProbeFile.lean` and `Read/ReadToEnd.lean` name the ranges they use (`IoArgs`).
`ioArgs` gives them from the precondition that the file functions share (`IoOk`, `Topology/IoContract.lean`).
-/

namespace ProverAsm.Runtime.Topo.Read

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {tb v : BitVec 64} {take fds : List Blk}
  {m : MachineData}

/-- A range with a name, and one with none, are apart. -/
theorem apart_named {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h : OffNamed tb a n) (h' : ∀ p, InRange b k p → Named tb p) : Apart a n b k :=
  apart_of_off hn hk ha hb fun i hi hp ↦ h i hi (h' _ hp)

theorem osf_mem : ((Kraken.label! hrkOsFunctions).toBitVec, 8) ∈ hrkWrites := by simp [hrkWrites]

theorem ioRds_reads {r : Blk} (h : r ∈ ioRds) : 0 < r.2 ∧ r ∈ hrkReads := by
  simp only [ioRds, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨Nat.succ_pos 7, hrkReads_sym (by simp [hrkLibcSyms])⟩
  · exact ⟨Nat.succ_pos 7, hrkReads_sym (by simp [hrkLibcSyms])⟩
  · exact ⟨Nat.succ_pos 23, hrkReads_osTable⟩

/-- **The ranges of a read function** at a call with the image facts, `v` the header and `fds` the descriptor. -/
theorem ioArgs (h : IoOk rt S σ tb take m) (hv : OutN σ S tb m v 24) (ho : OffB take v 24)
    (hf : ∀ r ∈ fds, 0 < r.2 ∧ CallerBytes σ S m r.1 r.2 ∧ Apart v 24 r.1 r.2 ∧ OffB take r.1 r.2 ∧
      OffNamed tb r.1 r.2) : IoArgs σ S take v fds m := by
  obtain ⟨-, hk, hn⟩ := h
  obtain ⟨⟨hvc, hvg⟩, hvn⟩ := hv
  have hk' := hk
  obtain ⟨-, -, -, -, hst, ⟨-, -, os, ⟨gt, -⟩, -, ap, ns, -, ga, -⟩, -, -⟩ := hk
  obtain ⟨o1, o2, o3⟩ := hst _ osf_mem
  have osfN : ∀ p, InRange osf 8 p → Named tb p := fun p hp ↦ .inr (.inl ⟨_, hrkRegions_write osf_mem, hp⟩)
  have rdN : ∀ r ∈ ioRds, ∀ p, InRange r.1 r.2 p → Named tb p := fun r hr p hp ↦
    .inr (.inl ⟨r, hrkRegions_read (ioRds_reads hr).2, hp⟩)
  refine ⟨⟨hvc, hvg⟩, ⟨⟨o1, o2, fun i hi ↦ ⟨(o3 i hi).2, (o3 i hi).1⟩⟩, ga _ osf_mem⟩,
    apart_named (Nat.succ_pos 23) (Nat.succ_pos 7) hvc.2.1 o2 hvn osfN, fun r hr ↦ ?_, fun r hr i hi hb ↦ ?_,
    ⟨gt _ (by simp [hrkLibcSyms]), gt _ (by simp [hrkLibcSyms]), os⟩⟩
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨h0, hrr⟩ := ioRds_reads hr
      obtain ⟨h1, h2⟩ := ns r (hrkRegions_read hrr)
      exact ⟨h0, ⟨hrkReads_mapped hk' hrr, h1, fun i hi ↦ ⟨(h2 i hi).2, (h2 i hi).1⟩⟩,
        apart_named (Nat.succ_pos 23) h0 hvc.2.1 h1 hvn (rdN r hr), ap _ osf_mem r hrr⟩
    · obtain ⟨h0, h1, h2, -, h4⟩ := hf r hr
      exact ⟨h0, h1, h2, (apart_named h0 (Nat.succ_pos 7) h1.2.1 o2 h4 osfN).symm⟩
  · rcases List.mem_append.mp hr with hr | hr
    · rcases mem_ws hr with rfl | rfl
      · exact ho i hi hb
      · exact hn _ hb (osfN _ (inRange_at o2 hi))
    · rcases List.mem_append.mp hr with hr | hr
      · exact hn _ hb (rdN r hr _ (inRange_at (ns r (hrkRegions_read (ioRds_reads hr).2)).1 hi))
      · exact (hf r hr).2.2.2.1 i hi hb

end

end

end ProverAsm.Runtime.Topo.Read
