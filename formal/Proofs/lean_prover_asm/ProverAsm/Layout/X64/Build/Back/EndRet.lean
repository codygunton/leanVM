module

public import ProverAsm.Layout.X64.Build.Back.EndFacts
public import ProverAsm.Layout.X64.Build.Back.FreeCall
public import ProverAsm.Layout.X64.Build.D3.Site
public import ProverAsm.Layout.X64.Build.Disp.Taken
public import ProverAsm.Runtime.LibcWitness.Common
public import ProverAsm.Layout.X64.Build.Back.EndModel
public import ProverAsm.Contract.Layout.TraceFrame
public import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Prove.Copy
public import ProverAsm.Layout.X64.Build.S2Kit
public import ProverAsm.Layout.X64.Build.Stops
public import ProverAsm.Layout.X64.Build.S2ACuts
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import NativeRustcProverX64.Transcript.Proof.Common
public import ProverAsm.Layout.X64.Build.WalkFast
public import Elf.X64.Sym.Cfg.CallFast
public import ProverAsm.Layout.X64.Build.S2BCuts
public import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Commit.X64.Absorb.ASink
public import ProverAsm.Layout.X64.Build.D2.Cuts
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.T.Base
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Bufs
public import ProverAsm.Commit.X64.Keep.Inv
public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.LeafHash.Basic
public import ProverAsm.Layout.X64.Build.Disp.Cut
public import ProverAsm.Layout.X64.Build.Disp.Open
public import ProverAsm.Layout.X64.Build.Cuts
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Trampoline
public import ProverAsm.Runtime.Sites.WitnessBuild
public import ProverAsm.Runtime.LibcWitness.Site
public import ProverAsm.Layout.X64.Build.S3.PadRun
import ProverAsm.Contract.Prove.HoldWarm
public import ProverAsm.Layout.X64.Build.Back.EndPost

/-!
# The build's return (2656) (x86-64): `TABLES`, and the model's buffers as lists

- `end_gpow`: `g_pow`'s `TABLES` is at the return as at the start.
- `vecs_of`: the `Vec`s at a place of the frame hold the model's buffers.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Bus.Callees (LayoutAt)
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Disp

set_option Elab.async false

public section

/-- Two steps from a base. -/
theorem at_at (x : BitVec 64) (i j : Nat) : ProverAsm.Statement.at' (ProverAsm.Statement.at' x i) j = off x (i + j) :=
    add_ofNat_add x i j

/-- A word as a number of the statement's. -/
theorem nat8 {d : DataMem} {x : BitVec 64} {v : BitVec 64} (h : WordAt d x 8 v.toNat) :
    ProverAsm.Statement.NatAt (fun _ ↦ True) d x 8 v.toNat :=
  ProverX64V3Clmul.KeccakGkr.Prove.natAt_of_wordAt h (v.isLt.trans_eq (by decide))

/-- A literal word as a number of the statement's. -/
theorem natL {d : DataMem} {x : BitVec 64} {v : Nat} (h : WordAt d x 8 v) (hv : v < 256 ^ 8) :
    ProverAsm.Statement.NatAt (fun _ ↦ True) d x 8 v :=
  ProverX64V3Clmul.KeccakGkr.Prove.natAt_of_wordAt h hv

/-- A buffer whose slots hold `xs`, as the statement's slice. -/
theorem slice_of {d : DataMem} {p : BitVec 64} {xs : Array K} (hp : p ≠ 0 ∧ p.toNat % 8 = 0)
    (hw : NoWrap p (8 * xs.size))
    (hk : ∀ (i : Nat) (hi : i < xs.size), KsAt d (off p (8 * i)) [xs[i]]) :
    ProverAsm.Statement.SliceAt 8 8 (ProverAsm.Statement.KAt fun _ ↦ True) d p.toNat xs.toList := by
  refine ⟨fun h0 ↦ hp.1 (BitVec.eq_of_toNat_eq h0), hp.2, hw, fun i hi ↦ ?_⟩
  have hi : i < xs.size := hi
  have := Jobs.Counters.KsAt.wordAt (hk i hi) (c := 0) Nat.one_pos
  rw [show 8 * 0 = 0 from rfl, show ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x from fun x ↦ BitVec.add_zero x] at this
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact nat8 this

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
      {q : BitVec 64}

omit [Host] in
/-- The words' `Vec`s: an array of `Vec`s whose buffers hold `xs`. -/
theorem vecs_of {d : DataMem} {x : BitVec 64} {k n : Nat} {ps : Nat → BitVec 64} {xs : Array (Array K)}
    (hk : xs.size = k)
    (hx : x ≠ 0 ∧ x.toNat % 8 = 0) (hw : NoWrap x (24 * k)) (hv : ∀ w < k, VecX d (off x (24 * w)) (ps w) n)
    (hs : ∀ (w : Nat) (hw : w < xs.size), xs[w].size = n ∧ NoWrap (ps w) (8 * n) ∧ ∀ (i : Nat) (hi : i < xs[w].size),
    KsAt d (off (ps w) (8 * i))
      [xs[w][i]]) :
    ProverAsm.Statement.SliceAt 24 8 (ProverAsm.Statement.VecKAt fun _ ↦ True) d x.toNat (xs.toList.map (·.toList)) :=
        by
  subst hk
  refine ⟨fun h0 ↦ hx.1 (BitVec.eq_of_toNat_eq h0), hx.2, by rw [List.length_map]; exact hw, fun i hi ↦ ?_⟩
  have hi : i < xs.size := by simpa using hi
  rw [List.getElem_map, Array.getElem_toList, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨⟨cap, h0, h1, h2, h3, h4, h5, h6⟩, -⟩ := hv i hi
  obtain ⟨s1, s2, s3⟩ := hs i hi
  have back : ∀ {y : BitVec 64} {v : Nat}, UsizeAt d y v → ProverAsm.Statement.NatAt (fun _ ↦ True) d y 8 v := fun h ↦
    ProverX64V3Clmul.KeccakGkr.Prove.natAt_of_wordAt (ProverAsm.Bus.X64.wordAt_of_usizeAt h) (h.1.trans_eq (by decide))
  rw [← s1] at h2 h3 s2
  exact ⟨cap, (ps i).toNat, back h0, back h1, back h2, h3, h4, slice_of ⟨h5, h6⟩ s2 s3⟩

/-- `TABLES`' bytes are as at the start. -/
theorem gpow_same (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {d : MachineData}
    (f1 : ∀ b ∈ fr, b ∈ a.taken)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d) {i : Nat}
    (hi : i < 56) :
    d.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = m0.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64
        i) := by
  have hT := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTr := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq : TabB (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := inR _ hi
  obtain ⟨hm, hn⟩ := tab_firm h hq
  refine byte_same h hS8 P hm (fun ho ↦ hn (.inl (.inl ho))) (Fragment.not_scratchRet_of_offStack h.rtPre.1 hT hq)
    (fun hx ↦ (pool_firm h (late_bytes hx) hm).2 hq) (fun hx ↦ h.scratchTables hx hq)
    (fun hx ↦ hTr _ ⟨_, List.mem_singleton_self _, hq⟩ ⟨_, List.mem_cons_self, hx⟩)
    (fun hx ↦ hTr _ ⟨_, List.mem_singleton_self _, hq⟩ ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_singleton_self _))))), hx⟩)
    fun ⟨b, hb, hx⟩ ↦ hTr _ ⟨_, List.mem_singleton_self _, hq⟩ ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_left _
      (List.mem_append_right _ (f1 _ hb)))), hx⟩

/-- A buffer of `TABLES`: a live block of the start, of `2^16` words or more. -/
theorem gp_block (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {b : BitVec 64 × Nat}
    (hb : b ∈ gPowBlocks m0.dmem) :
    b ∈ σ0.live ∧ 8 * 2 ^ 16 ≤ b.2 ∧ InRange b.1 b.2 b.1 := by
  obtain ⟨-, -, -, -, hst⟩ := h.gpow
  have h0 := h.tablesBuilt
  rw [ProverAsm.Contract.Prove.EntryImage.gPowBlocks_built h0] at hb
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
  rcases hst with h3 | ⟨-, hv⟩
  · have e := h3.2.symm.trans h0
    cases e
  obtain ⟨bf, cp, hc, hp, -, hle, hlv, -⟩ := hv k (List.mem_range.1 hk)
  have e1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
  have e2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
  dsimp only
  rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨hlv, by omega, ?_⟩
  unfold InRange
  rw [BitVec.sub_self]
  show 0 < _
  omega

/-- **`g_pow`'s `TABLES`** at the stop. -/
theorem end_gpow (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {d : MachineData}
    (f1 : ∀ b ∈ fr, b ∈ a.taken)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d) :
    GPowTablesAt σ d.dmem := by
  have hO := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have itm : ∀ {rs rs' : List (BitVec 64 × Nat)}, (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++
      [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ rs ++ rs' := fun {_ _} ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_singleton_self _))))
  have tkm : ∀ {b} {rs rs' : List (BitVec 64 × Nat)}, b ∈ fr → b ∈ buildReads proveBuildLoc m0 ++
      [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ rs ++ rs' := fun {_ _ _} hb ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (f1 _ hb)))
  refine ProverAsm.Contract.Prove.EntryImage.gPowTables_carry h.gpow (fun i hi ho ↦ ?_) (fun i hi ↦ ?_) (fun b hb hl ↦
      ?_) fun b hb hl q hq ↦ ?_
  · exact (tab_firm h (inR _ hi)).2 (loose_mono f1 (P.own _ ho))
  · exact gpow_same h hS8 f1 P hi
  · have hla := h.rtPre.2.2.1.2.2 b hl
    have h0 : InRange b.1 b.2 b.1 := by
      have := hla.2.2.2.2.1
      simp [InRange, this]
    rcases P.live_or hl with hy | hy | hy
    · obtain ⟨i, hi, he⟩ := List.mem_map.1 hy
      exact absurd ⟨b, hb, h0⟩ (h.scratchGPow ⟨_, List.mem_flatMap.2 ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩,
          he ▸ h0⟩)
    · exact absurd ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ (tkm hy)), h0⟩ (hB _ ⟨b, hb, h0⟩)
    · exact hy
  · have hla := h.rtPre.2.2.1
    refine byte_same h hS8 P (BarFix.mapped (hla.2.2 b hl).1 hq) (fun ho ↦ ?_) (Fragment.not_scratchRet_of_offStack
        h.rtPre.1 (hO b hb) hq)
      (h.gbPool b hb q hq) (fun hx ↦ h.scratchGPow hx ⟨b, hb, hq⟩) (fun hx ↦ hB _ ⟨b, hb, hq⟩ ⟨_, List.mem_cons_self,
          hx⟩)
      (fun hx ↦ hB _ ⟨b, hb, hq⟩ ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ itm), hx⟩)
      fun ⟨y, hy, hx⟩ ↦ hB _ ⟨b, hb, hq⟩ ⟨y, List.mem_cons_of_mem _ (List.mem_append_left _ (tkm hy)), hx⟩
    obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    exact hla.1 b hl i hi ho

end

end

#guard_axioms end_gpow

end ProverAsm.Layout.X64.Build.Back
