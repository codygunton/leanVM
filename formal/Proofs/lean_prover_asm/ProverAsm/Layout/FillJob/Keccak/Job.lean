module

public import ProverAsm.Layout.FillJob.Keccak.Task
public import ProverAsm.Heavy

/-!
# `KECCAK`'s fill's trampoline's claims, confined

`keccak_run`: `FillCtx::runs::<137, KeccakTable::fill::{closure#0}>::{closure#2}` runs every claim of the fill
(`fillJob .keccak`) as `ClaimRunIn` asks, under the block closure's contract (`KeccakBlockIn`) with `Sb` bytes of stack,
which also holds `memcpy`'s (`rt.budget ≤ Sb`), `Sb + 51600 ≤ S`.

The claim (`keccak_walk`): from the entry, the claim's tasks (`claim_step`), each a padding copy, the block's piece and
the column loop, then the return (`c2567_exit`) with the claim's rows the effect's and memory changed only on the
claim's stack and in the claim's rows.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverX64V3Clmul.Witness.Closure0Closure2

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **What the return leaves**: the callee-saved registers, the direction flag clear, the claim's tasks done, memory
changed only on the claim's stack and in the windows, and in the outer memory. -/
def KPost (x : Ctx) (m' : MachineData) : Prop :=
  Saved x.m0 m' ∧ m'.df = false ∧ MemC x m'.dmem ∧ Done x x.cl.stop m'.dmem ∧
    SameOutside x.m0.dmem m'.dmem (fun q ↦ scratch x.m0 x.S q ∨ x.Out q ∨ Unm x.m0 q)

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- A byte between the claim's stack's bottom and RSP at the entry is on its scratch. -/
theorem Ok.scratchOf (hx : Ok x) {p : BitVec 64} (h1 : x.lo.toNat ≤ p.toNat) (h2 : p.toNat < x.rsp0.toNat) :
    scratch x.m0 x.S p := by
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  simp only [scratch, InRange, Ctx.rsp0, Ctx.lo] at *
  rw [BitVec.toNat_sub]
  omega

/-- A byte of the outer stack is on the claim's scratch. -/
theorem Ok.lowScratch (hx : Ok x) {p : BitVec 64} (h : InRange x.lo (x.fr - 8#64 - x.lo).toNat p) :
    scratch x.m0 x.S p := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have e : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
  simp only [InRange] at h
  rw [e, BitVec.toNat_sub] at h
  have := p.isLt
  exact hx.scratchOf (by omega) (by omega)

/-- **The return**: from the epilogue, the trampoline returns with `KPost`. -/
theorem c2567_exit (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c2567 (P2567 x) g st) :
    Eventually x.tr (fun st' ↦ st'.pc = retOf x.m0 ∧
      rspOf st'.data = rspOf x.m0 + 8#64 ∧ KPost x st'.data) st := by
  obtain ⟨f20, hc, hdone, hdf⟩ := hA.p
  have h17 := g17_of hA
  refine At2.walkR x.lift hp hA (hx.in10 hA rfl rfl rfl f20) (cuts := cuts) (jt := jt) w2567 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := []) chk_2567
  have hso := hm.sameOutside_within hA.wf (lim := []) (by
    have := chk_2567; simp only [exitOk, Bool.and_eq_true] at this; exact this.2)
  have hfr := hx.fr_toNat
  have hft := hx.frTop
  let env := c2567.envAt k g st.data
  have b0 : env.regions[0]? = some (x.rsp0 - 48#64, 56) := by
    show (c2567.regions g)[0]? = _
    rw [Cut.regions_get]
    show some (g 17, 56) = _
    rw [h17]
  have b4 : env.regions[4]? = some (x.fr - 8#64, 51496) := by
    show (c2567.regions g)[4]? = _
    rw [Cut.regions_get]
    show some (g 20, 51496) = _
    rw [show g 20 = x.fr - 8#64 from f20]
  have dirtyS : ∀ q, InLim env (c2567.dirty ++ []) q → scratch x.m0 x.S q := by
    intro q ⟨r, hr, b, sz, hb, hq1, hq2⟩
    simp only [c2567, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hlo := hx.lo_toNat
    rcases hr with rfl | rfl
    · rw [b0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have e := (hx.pushByte (i := 0) (by decide)).1
      rw [BitVec.add_zero] at e
      simp only at hq1 hq2
      rw [e] at hq1 hq2
      refine hx.scratchOf (by simp only [Ctx.rsp0] at *; omega) (by simp only [Ctx.rsp0] at *; omega)
    · rw [b4] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have e := hx.frOff (o := 0) (by decide)
      rw [BitVec.add_zero] at e
      simp only at hq1 hq2
      rw [e] at hq1 hq2
      refine hx.scratchOf (by simp only [Ctx.rsp0] at *; omega) (by simp only [Ctx.rsp0] at *; omega)
  refine .done _ ⟨h1, h2, h3, hm.df.trans hdf, hc.frame hso fun a h ↦ (noLim a h).elim,
    done_frame hx hdone hso (fun a h ↦ (noLim a h).elim), h4.mono ?_⟩
  rintro q (h | h | h | h)
  · exact .inl (dirtyS q h)
  · exact h.elim
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- What a claim reaches: the return with `KPost`, or a stop entry. -/
def ClaimEnd (x : Ctx) (st' : MachineState) : Prop :=
  (st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ KPost x st'.data) ∨ x.Stp st'

/-- **The claim's tasks**, from the loop's head to the return. -/
theorem claim_step (hp : Placed code k) (hx : Ok x) (hspec : KeccakBlockIn x.rt x.Sb)
    (hmc : x.rt.budget ≤ x.Sb) :
    ∀ n (g : Nat → BitVec 64) (st : MachineState), At2 k x.m0 48 x.Out NoH head (Ph x) g st →
      x.cl.stop - (g 26).toNat ≤ n → Eventually x.tr (ClaimEnd x) st
  | n, g, st, hA, hn => by
    have ht := hA.p.2.1
    refine (task_step hp hx hspec hmc hA).bindR fun st1 h1 ↦ ?_
    rcases h1 with ⟨g1, hA1, e1⟩ | hstop
    · refine (c52_step hp hx hA1).bindR fun st2 h2 ↦ ?_
      rcases h2 with ⟨g2, hA2, e2⟩ | ⟨g2, hA2⟩
      · cases n with
        | zero => have := ht.2.1; omega
        | succ n => exact claim_step hp hx hspec hmc n g2 st2 hA2 (by rw [e2, e1]; omega)
      · exact (c2567_exit hp hx hA2).monoR fun _ h ↦ .inl h
    · exact .done _ (.inr hstop)

/-- **`KECCAK`'s trampoline on a claim**: from its entry, the return with `KPost`, or a stop
entry. -/
theorem keccak_walk (hp : Placed code k) (hx : Ok x) (hspec : KeccakBlockIn x.rt x.Sb)
    (hmc : x.rt.budget ≤ x.Sb) : Eventually x.tr (ClaimEnd x) ⟨x.m0, Host.addrOf k⟩ :=
  (to_c10 hp hx).bindR fun _ ⟨_, hA1⟩ ↦ (c10_step hp hx hA1).bindR fun _ ⟨g2, hA2⟩ ↦
    claim_step hp hx hspec hmc _ g2 _ hA2 le_rfl

end

section
variable [Host] {k : Nat}

/-- **`KECCAK`'s fill's trampoline's claims, confined**, under its block closure's contract with `Sb` bytes of stack. -/
theorem keccak_run (hp : Placed code k) {rt : Runtime} {S Sb : Nat} (hspec : KeccakBlockIn rt Sb)
    (hmc : rt.budget ≤ Sb) (hS : Sb + 51600 ≤ S) (T : Nat) (y : FillEnv) (vt : BitVec 64) (a : FillArgs)
    (tb : List (BitVec 64 × Nat)) (cell : BitVec 64)
    {Stp : MachineState → Prop} (hstp : FillStop a.trace a.prog Stp) :
    ClaimRunIn rt S T (fillJob .keccak y.data vt a.height) cell (FillInv32 .keccak y a tb) (FillBytes .keccak y a tb)
      (fillEff .keccak a) (fillW .keccak a) (fun _ ↦ FillRd .keccak y a tb) Stp := by
  intro cl hcl m ⟨hrdi, hrsi, hrdx, hst, hal, hnoJ, _, hinv, _, hdf⟩ hgot
  let x : Ctx := ⟨m, rt, S, Sb, cl, y, a, tb, Stp⟩
  have hx : Ok x :=
    { rdi := hrdi, rsi := hrsi, rdx := hrdx, claim := hcl.1, stopLe := hcl.2.1, stack := hst, align := hal,
      big := hS, noJ := hnoJ, inv := hinv, got := hgot, df := hdf, stops := hstp }
  have hentry : (fillJob .keccak y.data vt a.height).entry = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hentry]
  refine (keccak_walk (x := x) hp hx hspec hmc).monoR fun st' h ↦
    h.imp_left fun ⟨hpc, hsp, hsv, hdf', hM, hdone, hso⟩ ↦ ⟨hpc, hsp, fun p hs ↦ ?_, hsv, hdf'⟩
  by_cases hw : fillW .keccak a cl p
  · obtain ⟨kk, hk⟩ := hw
    rw [hdone kk p hk, fillEff_eq, get?_wordsEff_of hx.layout.noWrap hx.layout.apart cl m.dmem hk]
  rw [fillEff_get?_not hx.layout cl m.dmem hw]
  by_cases hu : Unm m p
  · refine hM p fun h ↦ h.elim (fun h ↦ (hx.stackOff h).1 hu) fun h ↦ ?_
    have := hx.colMapped h
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this; cases this
  · refine hso p fun h ↦ ?_
    rcases h with h | (h | h) | h
    · exact hs h
    · exact hs (hx.lowScratch h)
    · exact hw h
    · exact hu h

end

#guard_axioms keccak_run

end

end ProverAsm.Contract.Layout.FillJobKeccak
