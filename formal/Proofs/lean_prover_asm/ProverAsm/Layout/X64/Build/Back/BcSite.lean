module

public import ProverAsm.Layout.X64.Build.Back.BcInline
public import ProverAsm.Layout.X64.Build.Back.JobBytes
public import ProverAsm.Layout.X64.Build.Jobs.Counters.Local
public import ProverAsm.Layout.X64.Build.Disp.Open
public import ProverAsm.Layout.X64.Build.Cuts

/-!
# The bytecode counters' dispatch (D5) (x86-64): its job's environment

`env5`: the job's environment in the frame. `reads5`: the bytes that the job reads are the frame's, the trace's or
`g_powers`' buffer's.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Jobs
    ProverAsm.Layout.X64.Build.Disp
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- **The job's environment**, in the frame at `F`: the window at `col`, `g_powers`' buffer at `gb`, the trace at
`tr`,
`bytecode_count`'s buffer at `p`. -/
def env5 (F col gb tr p : BitVec 64) : CountersEnv where
  data := F + BitVec.ofNat 64 816
  e := F + BitVec.ofNat 64 240
  e0 := F + BitVec.ofNat 64 1704
  v := F + BitVec.ofNat 64 1344
  f := F + BitVec.ofNat 64 848
  g := F + BitVec.ofNat 64 2176
  h := F + BitVec.ofNat 64 2184
  k := F + BitVec.ofNat 64 296
  gp := F + BitVec.ofNat 64 1264
  gb := gb
  tr := tr
  bb := p
  base := col

/-- The job's objects in the frame. -/
def frE5 : List (Nat × Nat) := [(816, 8), (240, 16), (1704, 8), (848, 16), (2176, 8), (2184, 8), (296, 16), (1344, 24),
    (1264, 24)]

end

public section

/-- What the trampoline reads: objects of the frame, `g_powers`' buffer, `bytecode_count`'s `Vec` and buffer. -/
theorem reads5 {F col gb tr p q : BitVec 64} {gpow : Array K} {bc : Array Nat}
    (hq : InRegions (countersReads (env5 F col gb tr p) gpow bc) q) :
    (∃ x ∈ frE5, InRange (F + BitVec.ofNat 64 x.1) x.2 q) ∨ InRange gb (8 * gpow.size) q ∨ InRange (off tr 192) 24 q ∨
    InRange p (4 * bc.size) q := by
  obtain ⟨r, hr, hq⟩ := hq
  simp only [countersReads, env5, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨(816, 8), by decide, hq⟩
  · exact .inl ⟨(240, 16), by decide, hq⟩
  · exact .inl ⟨(1704, 8), by decide, hq⟩
  · exact .inl ⟨(848, 16), by decide, hq⟩
  · exact .inl ⟨(2176, 8), by decide, hq⟩
  · exact .inl ⟨(2184, 8), by decide, hq⟩
  · exact .inl ⟨(296, 16), by decide, hq⟩
  · exact .inl ⟨(1344, 24), by decide, hq⟩
  · exact .inl ⟨(1264, 24), by decide, hq⟩
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr hq))

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sd : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd kc κ : Nat}
  {m0 dS : MachineData} {g0 g : Nat → BitVec 64} {wins : Array Win} {b : Bufs} {l : Nat → BitVec 64 × Nat} {σ : RtState}
      {ba : BufAddrs} {w : Nat}
  {st : MachineState} {q p : BitVec 64}

omit [Host] in
/-- A slot of the window is in it. -/
theorem word_sub {c : BitVec 64} {n w : Nat} {t : Claim} (hq : wordsW [c] w n t q) : InRange c (8 * n) q := by
  obtain ⟨j, h1, h2, h3⟩ := hq
  obtain rfl : j = 0 := Nat.lt_one_iff.1 h1
  have h3 : (q - c).toNat < 8 * min (t.stop * w) n := h3
  show (q - c).toNat < _
  omega

end

end

end ProverAsm.Layout.X64.Build.Back
