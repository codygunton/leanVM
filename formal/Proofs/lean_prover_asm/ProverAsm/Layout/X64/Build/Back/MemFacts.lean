module

public import ProverAsm.Layout.X64.Build.Back.BcFacts
public import ProverAsm.Layout.X64.Build.Back.JobBytes
public import ProverAsm.Layout.X64.Build.Back.BcCuts
public import ProverAsm.Contract.Commit.Layout
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Walks
public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Heavy
public import ProverAsm.Runtime.RegsIn
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Witness.X64.Tramp.Stream
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Arith
public import ProverAsm.Runtime.Sites.WitnessBuild

/-!
# The memory's columns (D4), 2126 to 2382 (x86-64): the facts

- `C4`: what holds at 2126 and stays, with the four windows as long as the memory. `I4 m`: a later memory, with the
first `m` slots of each window written.
- `C4.slot_ne`: the windows' slots are different.
- `I4.move`: across writes of the frame, of `IN_TASK`, of slots from `m` on and of the stack below. `C4.done`: with
  all
slots written, the facts after the memory's fill.
- `cell_src`: the bytes of the memory's cells.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Jobs
    ProverAsm.Layout.X64.Build.Disp

set_option Elab.async false

@[expose] public section

end

public section

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec
    64} {sc : Scratches}
    {a : BuildArgs} {cd κ : Nat}
  {m0 dS d d' : MachineData} {g0 g g' : Nat → BitVec 64} {wins : Array Win} {b : Bufs} {l : Nat → BitVec 64 × Nat}
      {σ : RtState} {ba : BufAddrs}
    {m : Nat}
  {q : BitVec 64}

/-! ## The memory's bytes -/

omit [Host] in
/-- A page of the memory and the pages' addresses are blocks that the build gives back at its end. -/
theorem pages_taken {p : Nat} (hp : p < a.mem.pages.size) (hb : a.mem.pages.size ≤ a.pagesCap) :
    (a.pages p, 32 * 2 ^ 16) ∈ a.taken ∧ (a.pagesBuf, 8 * a.pagesCap) ∈ a.taken := by
  unfold BuildArgs.taken
  refine ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩))),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))⟩
  rw [ite_eq_right (by omega)]
  exact List.mem_singleton_self _

/-- The bytes that the fill reads of the memory: the execution's first 32, the pages' addresses, the pages, the
unwritten cell. -/
@[expose] def cellReads (a : BuildArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(proveBuildLoc.exec m0, 32), (a.pagesBuf, 8 * a.mem.pages.size), (addrOf unwrittenCellLabel, 32)] ++
    (List.range a.mem.pages.size).map fun p ↦ (a.pages p, 32 * 2 ^ 16)

/-- The unwritten cell at the start. -/
theorem unwritten_at (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) :
    BytesAt m0.dmem (addrOf unwrittenCellLabel)
    (List.replicate 32 0) :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (unwrittenCellLabel, List.replicate 32 0) (by
      simp [buildTables, unwrittenCellTables])).1.1

/-- **They are as at the start**, bytes that a job may use. -/
theorem cell_src (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l (freed1 a) (fun _ ↦ False) σ d)
    (hq : InRegions (cellReads a m0) q) :
    SrcByte S σ0 T pool wp cell tb sc m0 l σ d q ∧ (m0.dmem.get? q).isSome := by
  obtain ⟨⟨-, -, ⟨cap, c0, -, -, c3⟩, -, -⟩, hc0, -⟩ := h.args.1
  have hcap : a.mem.pages.size ≤ a.pagesCap := (wordOf_usizeAt c0).symm.trans (wordOf_usizeAt hc0) ▸ c3.1
  have lv : ∀ {x : BitVec 64 × Nat}, x ∈ a.taken → InRange x.1 x.2 q → (m0.dmem.get? q).isSome := fun hx hq ↦
    BarFix.mapped (h.rtPre.2.2.1.2.2 _ (taken_live h hx)).1 hq
  have tl : ∀ {x : BitVec 64 × Nat}, x ∈ a.taken → x ∈ srcL a m0 := fun hx ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
  -- the steps' buffer is apart from the memory's blocks
  have nb : ∀ {x : BitVec 64 × Nat}, x ∈ (List.range a.mem.pages.size).map (fun p ↦ (a.pages p, 32 * 2 ^ 16)) ++
      (if a.pagesCap = 0 then [] else [(a.pagesBuf, 8 * a.pagesCap)]) → InRange x.1 x.2 q → ¬ InRegions (freed1 a) q :=
          fun {x} hx hq ⟨y, hy, hin⟩ ↦
        by
    have hpt := (List.pairwise_append.1 (List.pairwise_append.1 h.front_pw).1).2.1
    unfold BuildArgs.taken at hpt
    have hxt : x ∈ a.taken := List.mem_append_left _ (List.mem_append_left _ hx)
    have hyt : y ∈ a.taken := List.mem_append_right _ hy
    exact Fragment.not_apart (h.rtPre.2.2.1.2.2 _ (taken_live h hxt)).2.1 (h.rtPre.2.2.1.2.2 _ (taken_live h hyt)).2.1
        hq hin
      ((List.pairwise_append.1 hpt).2.2 x (List.mem_append_left _ hx) y hy)
  obtain ⟨r, hr, hq⟩ := hq
  simp only [cellReads, List.cons_append, List.nil_append, List.mem_cons, List.mem_map, List.mem_range] at hr
  rcases hr with rfl | rfl | rfl | ⟨p, hp, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    have hin : InRange (proveBuildLoc.exec m0) 296 (proveBuildLoc.exec m0 + BitVec.ofNat 64 i) := inR _ (by omega)
    have hm := execAt_mapped h.args.1 i (by omega)
    exact ⟨src_byte h hS8 P (r := (proveBuildLoc.exec m0, 296)) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ List.mem_cons_self)))
      hin hm (arg_nfr h P.sub (List.mem_append_left _ List.mem_cons_self) hin), hm⟩
  · have h0 : 0 < a.mem.pages.size := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hq
      exact absurd hq (Nat.not_lt_zero _)
    have hm := (pages_taken h0 hcap).2
    have hin : InRange a.pagesBuf (8 * a.pagesCap) q := Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left 8 hcap)
    have hms := lv hm hin
    exact ⟨src_byte h hS8 P (tl hm) hin hms (nb (x := (a.pagesBuf, 8 * a.pagesCap)) (List.mem_append_right _ (by
      rw [ite_eq_right (by omega)]; exact List.mem_singleton_self _)) hin), hms⟩
  · have hm : (addrOf unwrittenCellLabel, 32) ∈ buildTabs :=
      List.mem_append_left _ (List.mem_map.2 ⟨(unwrittenCellLabel, List.replicate 32 0),
      by simp [buildTables, unwrittenCellTables], rfl⟩)
    have hms : (m0.dmem.get? q).isSome := by
      obtain ⟨i, hi, rfl⟩ := inRange_eq hq
      have := unwritten_at h i (by simpa using hi)
      exact this ▸ rfl
    refine ⟨src_byte h hS8 P (List.mem_append_right _ hm) hq hms fun ⟨y, hy, hin⟩ ↦ ?_, hms⟩
    have hyt : y ∈ a.taken := P.sub y hy
    have hro := List.mem_append_right
      (ProverAsm.Statement.vtableRegions buildVtables ++
        ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel]) (tab_rod hm)
    exact Fragment.not_apart (h.regions.2.1 _ hro).1.1 (h.rtPre.2.2.1.2.2 _ (taken_live h hyt)).2.1 hq hin
      (h.regions.2.2 _ hro y (List.mem_append_left _ (List.mem_append_right _ hyt)))
  · have hm := (pages_taken hp hcap).1
    have hms := lv hm hq
    exact ⟨src_byte h hS8 P (tl hm) hq hms (nb (List.mem_append_left _ (List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩))
        hq), hms⟩

end

end

end ProverAsm.Layout.X64.Build.Back
