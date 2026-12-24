module

public import ProverAsm.Bus.X64.LayoutOf.Drops.Flushes.Head
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Drops.Flushes.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFlushesFlushes

/-!
# `drop_glue::<Flushes>`: a row's buffer, and the next

After a row's forms' drop (`dr sd`) its buffer, never empty, is freed (`dr_gen`). After that `free`
(`fr sd`) comes the next row, or past the last row the side's buffer: `push`'s `free` (`pb`) or `q`;
`pull`'s by a tail call, or the return (`fr0_step`, `fr1_step`). At `q`, `pull`'s row `0`, or its
buffer's tail call, or the return (`q_step`); `pb`, the `free` of `push`'s buffer (`pb_step`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.Drops.Flushes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (envAt_vars gOf_some gOf_cut)
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutFlushesFlushes

set_option Elab.async false

@[expose] public section

sym_walk wDr0 := run code (jumpTable code) cuts (dr 0).i (dr 0).S
sym_walk wDr1 := run code (jumpTable code) cuts (dr 1).i (dr 1).S
sym_walk wFr0 := run code (jumpTable code) cuts (fr 0).i (fr 0).S
sym_walk wFr1 := run code (jumpTable code) cuts (fr 1).i (fr 1).S
sym_walk wPb := run code (jumpTable code) cuts pb.i pb.S
sym_walk wQ := run code (jumpTable code) cuts q.i q.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f : FlushesRs} {s : FlushesShape}
  {m0 : MachineData}

/-- **A `free` leaf on the live block `x`** (RDI `x`'s address), the rest `L'` kept. -/
theorem free_leaf (hfree : FreeSpec rt Sr) (hSr : Sr + 64 ≤ S) (h : DropFlushesPre rt S σ0 f s m0)
    {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {x st1 : MachineState}
    (hA : AtF k m0 S σ0 s A P g x) (hA0 : Std 64 A = true) {Sy : SState}
    (hm : Match (A.envAt k g x.data) Sy st1.data) {i : Nat} (hpc : Stop.Ok (A.envAt k g x.data) k st1 (.call "free" i))
    (hww : writesWithin Sy [(0, 0, 8)] = true) (hrspS : Sy.reg .rsp = some (.ptr 0 0)) {v : Sym}
    (hrdiS : Sy.reg .rdi = some v) {y : BitVec 64 × Nat} (hv : v.eval (A.envAt k g x.data) = y.1)
    {L' : List (BitVec 64 × Nat)} (hM : Mem rt σ0 m0 s.blocks (y :: L') x.data)
    (hreg : RegsIn [(reg m0 .rdi, 48)] L' A g) (hi : B.i = i) {p : Nat}
    (hok : callOk2 [] [] [] A B p Sy [(0, 0, 8)] [] [] = true)
    (hcov : (A.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf [] []) A B) = true)
    (hal : B.aliases = []) (hbd : B.bounds = []) (hp : B.rs.length ≤ p)
    (hP' : ∀ d2 : MachineData, Mem rt σ0 m0 s.blocks L' d2 → P' g d2) :
    Eventually (step1 Host.exe) (fun st2 => AtF k m0 S σ0 s B P' g st2) st1 := by
  have hgo : gOf [] (A.envAt k g x.data) = g := rfl
  have := call_step (pre_in h) hSr (by decide) hA hA0 hm hpc hww hrspS (ys := [y]) (L' := L') (by simp) hM hreg
    (fun σ => hfree σ y.2) (fun σ hcin _ _ => free_call (hcin [] (by simp) (by simp))
      (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdiS, hv])) hi hok hcov hal hbd
    (fun _ _ => fresh2_none hp) (P' := P') (by rw [hgo]; exact hP')
  rwa [hgo] at this

/-- **After a row's forms' drop**: the row's buffer word is not `0`; the `free` of the buffer. -/
theorem dr_free (hfree : FreeSpec rt Sr) (hSr : Sr + 64 ≤ S) (h : DropFlushesPre rt S σ0 f s m0)
    {sd : Nat} (hsd : sd < 2) {g : Nat → BitVec 64} {x : MachineState}
    (hA : AtF k m0 S σ0 s (dr sd) (PDr rt σ0 m0 f s sd) g x) :
    ((dr sd).envAt k g x.data).load 3 0 8 ≠ 0 ∧
      ∀ {Sy : SState} {st1 : MachineState}, Match ((dr sd).envAt k g x.data) Sy st1.data →
        Stop.Ok ((dr sd).envAt k g x.data) k st1 (.call "free" (fr sd).i) →
        writesWithin Sy [(0, 0, 8)] = true → Sy.reg .rsp = some (.ptr 0 0) → Sy.reg .rdi = some (.var 22) →
        callOk2 [] [] [] (dr sd) (fr sd) 4 Sy [(0, 0, 8)] [] [] = true →
        ((dr sd).dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf [] []) (dr sd) (fr sd)) = true →
        Next k rt S σ0 f s m0 (rowNode sd 1) g st1 := by
  have hS : 64 ≤ S := by omega
  obtain ⟨i, hi', hrow, h22, hM⟩ := hA.p
  obtain ⟨hil, h19, h20, h21⟩ := hrow
  obtain ⟨hcl, hc0⟩ := row_cap h hsd hil hi'
  have hfs := (side_at h hsd).2.2 i hil hi'
  have hc := (std_row hsd).2.1
  have hbl : ((side s sd).rows[i]).buf.block 24 = [(((side s sd).rows[i]).buf.ptr, 24 * ((side s sd).rows[i]).buf.cap)] :=
    block_one hc0
  have l0 : ((dr sd).envAt k g x.data).load 3 0 8 = BitVec.ofNat 64 ((side s sd).rows[i]).buf.cap :=
    load_row h hS hA hc rfl hsd hil h19 hM (fun b hb => List.mem_append_right _ (buf_live s sd (i + 1) hb))
      (by decide) (by rw [off_zero]; exact hfs.1.1)
  refine ⟨fun he => hc0 ((ofNat_eq0 hfs.1.1.1).mp (by rw [← l0, he]; rfl)), fun hm hpc hww hrsp hrdi hok hcov => ?_⟩
  rw [hbl, List.singleton_append] at hM
  refine Eventually.mono (free_leaf hfree hSr h hA hc hm hpc hww hrsp hrdi (y := (_, _)) h22 hM
    (regs_row h rfl (hA.fixed.regs .rdi) hsd hil h19 (buf_live s sd (i + 1))) rfl hok hcov rfl rfl (by simp [fr, mk])
    (P' := PFr rt σ0 m0 f s sd) fun d2 hM2 => ⟨i, ⟨hil, h19, h20, h21⟩, hM2⟩)
    fun st2 hA2 => .inr ⟨rowNode sd 2, g, at_node (node_row sd hsd).2.2 (fact_row sd hsd).2.2 hA2, ?_⟩
  rw [μ_row hsd 2 (by decide), μ_row hsd 1 (by decide)]
  omega

theorem dr0_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (h : DropFlushesPre rt S σ0 f s m0) {g : Nat → BitVec 64} {x : MachineState}
    (hA : AtF k m0 S σ0 s (dr 0) (PDr rt σ0 m0 f s 0) g x) : Next k rt S σ0 f s m0 (rowNode 0 1) g x := by
  obtain ⟨h0, hstep⟩ := dr_free hfree hSr h (by decide) hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wDr0 ⟨trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun _ ⟨_, hcd, _⟩ => ?_, fun _ ⟨_, hcd, _⟩ => ?_, fun _ ⟨_, hcd, _⟩ => ?_,
    fun st1 ⟨hm, _, hpc⟩ => hstep hm hpc (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel), trivial⟩
  all_goals
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, DyingNext.cmp_eq, beq_iff_eq] at hcd
  · exact h0 hcd.2.2.1
  · exact h0 hcd.2.2.1
  · exact h0 hcd.2.1

theorem dr1_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (h : DropFlushesPre rt S σ0 f s m0) {g : Nat → BitVec 64} {x : MachineState}
    (hA : AtF k m0 S σ0 s (dr 1) (PDr rt σ0 m0 f s 1) g x) : Next k rt S σ0 f s m0 (rowNode 1 1) g x := by
  obtain ⟨h0, hstep⟩ := dr_free hfree hSr h (by decide) hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wDr1 ⟨trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun _ ⟨_, hcd, _⟩ => ?_, fun _ ⟨_, hcd, _⟩ => ?_, fun _ ⟨_, hcd, _⟩ => ?_,
    fun st1 ⟨hm, _, hpc⟩ => hstep hm hpc (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel), trivial⟩
  all_goals
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, DyingNext.cmp_eq, beq_iff_eq] at hcd
  · exact h0 hcd.2.2.1
  · exact h0 hcd.2.2.1
  · exact h0 hcd.2.1

end

end

end ProverAsm.Bus.X64.LayoutOf.Drops.Flushes
