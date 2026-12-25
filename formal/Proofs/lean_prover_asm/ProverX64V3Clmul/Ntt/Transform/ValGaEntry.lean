module

public import ProverX64V3Clmul.Ntt.Transform.ValGaHin
public import ProverAsm.Contract.Commit.TransformEntry

/-!
# The gathered passes' facts, from the entry's facts

`Call.gaOk_of_entry`: `Call.GaOk`, the facts of `gatheredJt` and of the message's address that `TransformPre` does not
state, from `TransformEntry` with the gathered passes' jump table (`TransformEntryAt`'s `rw`, `scr`, `shared`, `jtSafe`,
`jtAt`, `msgNz`). Each caller of `transform` proves `TransformEntry` (`keep_entry`, `transform_entry`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverAsm.Contract.Commit.TransformFacts

@[expose] public section

/-- **The gathered passes' facts** (`Call.GaOk`), from the entry's, the table's buffers at any `ev` and `tb`. -/
theorem Call.gaOk_of_entry [Host] {c : Call} (h : Pre c) {ev tb : BitVec 64}
    (hE : TransformEntryAt c.exe c.rt c.S c.Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H gatheredJt ev tb c.m0) :
    c.GaOk := by
  obtain ⟨-, -, hRt, -⟩ := h.pre
  have hj : (addrOf gatheredJt.1, gatheredJt.2.length) ∈ entryRo gatheredJt :=
    List.mem_map.mpr ⟨gatheredJt, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  have hreg := hE.rw.entry (List.mem_append_right _ hj)
  have hdat : BytesAt c.m0.dmem (addrOf gatheredJt.1) gatheredJt.2 := (hE.jtAt _ (List.mem_singleton_self _)).1.1
  have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
    have := hRt.1.2.1
    have := hRt.1.1
    have := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := c.S) hRt.1.1
    unfold NoWrap
    omega
  have hmem : ∀ {q}, InRange (addrOf gatheredJt.1) gatheredJt.2.length q →
      InRegions (entryRw c.sc c.a ev tb c.m0 ++ entryRo gatheredJt) q :=
    fun hq ↦ ⟨_, List.mem_append_right _ hj, hq⟩
  -- a writable region is apart from the table
  have hoff : ∀ r ∈ entryRw c.sc c.a ev tb c.m0, ∀ q, InRange (addrOf gatheredJt.1) gatheredJt.2.length q →
      ¬ InRange r.1 r.2 q := fun r hr q hq ↦
    not_both_of_apart (hE.rw.cross hj hr) hreg.1.1 (hE.rw.entry (List.mem_append_left _ hr)).1.1 hq
  have harg : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, r ∈ entryRw c.sc c.a ev tb c.m0 :=
    fun r hr ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hr)
  have hit : (c.itA, 1) ∈ entryRw c.sc c.a ev tb c.m0 :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))))
  refine ⟨hdat, hreg.1.1, fun q hq ↦ ⟨⟨?_, ?_, fun hs ↦ hE.scr q hs (hmem hq), fun hd ↦ hE.shared q hd (hmem hq),
    not_both_of_apart hreg.1.2 hreg.1.1 hnw hq, fun he ↦ hoff _ hit q hq ?_⟩, gotApart_one hreg.2.2 hq,
    hoff _ (harg (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) (by simp [TransformArgs.regions])) q hq,
    hoff _ (harg (c.a.src, 32) (by simp [TransformArgs.regions])) q hq⟩, hE.msgNz⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact hreg.2.1 i hi
  · obtain ⟨i, hi, rfl⟩ := inRange_off hq
    show (c.m0.dmem.get? (addrOf gatheredJt.1 + BitVec.ofNat 64 i)).isSome
    rw [hdat i hi]
    rfl
  · rw [he]
    exact ProverX64V3Clmul.DispKit.inRange_self _

end

end ProverX64V3Clmul.Ntt.Transform
