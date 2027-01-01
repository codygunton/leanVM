module

public import ProverX64V3Clmul.Runtime.OnEach
public import ProverAsm.Layout.X64.Build.S4.FillAt
public import ProverX64V3Clmul.Runtime.OnPath
import ProverAsm.Layout.X64.Build.Back.Tables
import ProverAsm.Heavy

/-!
# The build's six fills in their order, and what comes after them, on one path (x86-64)

`warm_calls` and `ColdIn.calls` reach the call of each table's fill from 2009, once for each table. Here the same steps are put one after the other: from the head of table `t` its call, its
return, and from that return the head of table `t + 1`, up to the end of the tables' loop (2126).

- `WarmDone`, `ColdDone`: a fill's return `r` from its call `c`, for the arguments and the pool at `c`;
- `FillsTo L Call Done Stp P k t C`: on the path `L`, after the states `C`: the call of table `t`'s fill, its return, the call of table `t + 1`'s fill, and so on for `k` tables, and after the last
  return `P` of the states so far; or a stop;
- `ColdFillStep`: how a chain goes on at a fill's call with no pool, with what it then knows of the pool's setup; `CanIn.namedCall`: a call with its entry and return on the chain; **`ColdIn.order_by_in`**: the order below for any such step;
- **`warm_order_to`**, **`ColdIn.order_to`**: this from a table's head, from what each state at 2126 gives (`hend`). With two threads or more and no pool at 2009 that state has the pool that a
  fill set up (`MovedAt`).
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Layout.TableFill (Call ColdFill ColdPost FillPost)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Disp
    ProverAsm.Layout.X64.Build.Back
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.DispKit (Runs Can CanIn ChainKind LegRead namedLeg firstLeg leg_first NamedCall)
open ProverAsm.Runtime.X64.DispSite (SetupBack)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM
open scoped List

set_option Elab.async false

@[expose] public section

/-- **The return `r` of table `t`'s fill from its call `c` with a pool**: the call's precondition and the pool's placement, and `FillReturn` at the build's directive `ret`. -/
def WarmDone [Host] (rt : Runtime) (Sf : Nat) (cell tb : BitVec 64) (off ret : Nat) (a : BuildArgs) (t : Nat) (c r : MachineState) : Prop :=
  ∃ v, (v, kindOf t) ∈ tableKinds ∧ c.pc = Kraken.label! v.fill ∧ retOf c.data = Host.addrOf ret ∧
    ∃ σ T p wp sc x, sc.tbs 0 = tb ∧ sc.off = off ∧ CallArgs a t x ∧
      TableFill.Entry ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, kindOf t, x, c.data, none⟩ ∧ PoolPlaced σ T p wp cell sc c.data.dmem ∧
      r.pc = retOf c.data ∧ rspOf r.data = rspOf c.data + 8#64 ∧ FillReturn ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, kindOf t, x, c.data, none⟩ r.data

/-- **The return `r` of table `t`'s fill from its call `c` with no pool**, `n` threads detected: `ColdPost` at the build's directive `ret`. -/
def ColdDone [Host] (rt : Runtime) (Sf Si : Nat) (cell tb : BitVec 64) (off ret : Nat) (a : BuildArgs) (t n : Nat) (c r : MachineState) : Prop :=
  ∃ v, (v, kindOf t) ∈ tableKinds ∧ c.pc = Kraken.label! v.fill ∧ retOf c.data = Host.addrOf ret ∧
    ∃ σ p wp sc x, sc.tbs 0 = tb ∧ sc.off = off ∧ CallArgs a t x ∧
      TableFill.Entry ⟨rt, Sf, σ, 1, p, wp, cell, tb, sc, kindOf t, x, c.data, some n⟩ ∧ ColdFill ⟨rt, Sf, σ, 1, p, wp, cell, tb, sc, kindOf t, x, c.data, some n⟩ n ∧
      r.pc = retOf c.data ∧ rspOf r.data = rspOf c.data + 8#64 ∧ ColdPost ⟨rt, Sf, σ, 1, p, wp, cell, tb, sc, kindOf t, x, c.data, some n⟩ n Si (Disp.PlAt tb off) r.data

/-- **The fills of `k` tables from table `t` on, in their order after the states `C`**, each as `F` reads a next state: the call `c` of a table's fill (`Call`), its return `r` (`Done`), then the next table's.
After the last return, `P` of the states so far. Or a stop (`Stp`) in the place of a call or of a return; then nothing is said of what comes after it. -/
def FillsToOf (F : LegRead) (L : List MachineState) (Call : Nat → MachineState → Prop) (Done : Nat → MachineState → MachineState → Prop) (Stp : MachineState → Prop) (P : List MachineState → Prop) :
    Nat → Nat → List MachineState → Prop
  | 0, _, C => P C
  | k + 1, t, C => ∃ c, F L Stp C c ∧ (Stp c ∨ Call t c ∧ ∃ r, F L Stp (C ++ [c]) r ∧ (Stp r ∨ Done t c r ∧ FillsToOf F L Call Done Stp P k (t + 1) (C ++ [c] ++ [r])))

/-- **`FillsToOf` where each state is only named on the path `L`.** -/
def FillsTo (L : List MachineState) (Call : Nat → MachineState → Prop) (Done : Nat → MachineState → MachineState → Prop) (Stp : MachineState → Prop) (P : List MachineState → Prop) :
    Nat → Nat → List MachineState → Prop := FillsToOf namedLeg L Call Done Stp P

/-- **`ColdPost` with a fact `W` of the pool that the fill set up.** -/
def ColdPostOn [Kraken.Labels] (c : Call) (n Si : Nat) (Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop) (W : BitVec 64 → BitVec 64 → Prop) (m' : MachineData) : Prop :=
  ((n < 2 ∨ c.a.height ≤ ProverAsm.Model.Witness.Tables.runRows) ∧ FillPost c m') ∨
    ∃ σ1 σ' p wp m me, TableFill.PoolMade c n Si Pl σ1 σ' p wp m me ∧ W p wp ∧ FillPost (c.warm n σ' p wp (c.offTask me)) m'

/-- **How a chain of the kind `μ` goes on at the call of a fill with no pool**: from each return with `ColdPostOn`, and from each stop, on states `C'` that name at least those before the call and the call. `J C' p wp`: what is known on `C'` of a pool that the fill set up. `D0`: states that are named before the call. -/
def ColdFillStep [Host] (μ : ChainKind) (b : MachineState) (rt : Runtime) (Sf Si n : Nat) (cell tb : BitVec 64) (off : Nat) (Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop) (Stp : MachineState → Prop) (D0 : List MachineState)
    (J : List MachineState → BitVec 64 → BitVec 64 → Prop) : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → ∀ σ T pool wp (sc : Scratches) a, sc.off = off → FillStop a.trace a.prog Stp → ∀ m,
    TableFill.Entry ⟨rt, Sf, σ, T, pool, wp, cell, tb, sc, kind, a, m, some n⟩ → ColdFill ⟨rt, Sf, σ, T, pool, wp, cell, tb, sc, kind, a, m, some n⟩ n → ∀ (C : List MachineState) (P : List MachineState → Prop), D0 <+ C →
    (∀ C' q, C ++ [⟨m, Kraken.label! v.fill⟩] <+ C' → Runs Host.exe ⟨m, Kraken.label! v.fill⟩ q → q.pc = retOf m → rspOf q.data = rspOf m + 8#64 →
      ColdPostOn ⟨rt, Sf, σ, T, pool, wp, cell, tb, sc, kind, a, m, some n⟩ n Si Pl (J C') q.data → CanIn μ b C' q P) →
    (∀ C' q, C ++ [⟨m, Kraken.label! v.fill⟩] <+ C' → Runs Host.exe ⟨m, Kraken.label! v.fill⟩ q → Stp q → CanIn μ b C' q P) → CanIn μ b C ⟨m, Kraken.label! v.fill⟩ P

end

public section

/-- **A run with at most one call in a chain**: the callee's entry and its return are named, in their order. -/
theorem _root_.ProverX64V3Clmul.DispKit.CanIn.namedCall [Host] {μ : ChainKind} {b a : MachineState} {C : List MachineState} {P : List MachineState → Prop} {γ : Type} {Call Stp : MachineState → Prop} {Back : MachineState → MachineState → γ → Prop}
    {X : Option (MachineState × MachineState × γ) → MachineState → Prop} (h : NamedCall Call Stp Back X a) (h0 : ∀ q, X none q → Runs Host.exe a q → CanIn μ b (C ++ [a]) q P) (hs : ∀ s q, Stp q → Runs Host.exe a q → CanIn μ b (C ++ [a] ++ [s]) q P)
    (h1 : ∀ s e g q, Back s e g → X (some (s, e, g)) q → Runs Host.exe a q → CanIn μ b (C ++ [a] ++ [s] ++ [e]) q P) : CanIn μ b C a P :=
  .next h fun s hx _ r1 ↦ hx.elim (fun hx ↦ h0 s hx r1) fun ⟨_, hx⟩ ↦ .next hx fun e hx _ r2 ↦ hx.elim (fun hx ↦ hs s e hx (r1.trans r2)) fun ⟨g, hb, hx⟩ ↦ .next hx fun q hx _ r3 ↦ h1 s e g q hb hx ((r1.trans r2).trans r3)

theorem ColdPostOn.post [Kraken.Labels] {c : Call} {n Si : Nat} {Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop} {W : BitVec 64 → BitVec 64 → Prop} {m' : MachineData} (h : ColdPostOn c n Si Pl W m') : ColdPost c n Si Pl m' :=
  h.imp_right fun ⟨_, _, _, _, _, _, h1, _, h2⟩ ↦ ⟨_, _, _, _, _, _, h1, h2⟩

section
variable [Host] {μ : ChainKind} {b : MachineState} {rt : Runtime} {Sf Si n : Nat} {cell tb : BitVec 64} {off : Nat} {Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop} {Stp : MachineState → Prop} {D0 : List MachineState}

/-- From the fills' plain contract: nothing is known of the pool's setup. -/
theorem ColdFillStep.of_spec (h : TableFill.ColdFillsSpecS rt Sf Si cell tb off Pl Stp) : ColdFillStep μ b rt Sf Si n cell tb off Pl Stp D0 (fun _ _ _ ↦ True) :=
  fun v kind hv σ T pool wp sc a ho hst m he hK _ _ _ hr hs ↦ .next (h v kind hv σ T pool wp sc a n Stp ho hst m he hK) fun q hx _ r ↦ hx.elim
    (fun ⟨k1, k2, hF⟩ ↦ hr _ q (.refl _) r k1 k2 (hF.imp_right fun ⟨_, _, _, _, _, _, h1, h2⟩ ↦ ⟨_, _, _, _, _, _, h1, trivial, h2⟩)) fun h ↦ hs _ q (.refl _) r (h.elim id id)

/-- **From the contract with the setup's call named**: the call and the return of the setup are named after `D0`, and the pool is this setup's. -/
theorem ColdFillStep.of_call (h : TableFill.ColdFillsSpecBy rt Sf Si cell tb off Pl Stp) :
    ColdFillStep μ b rt Sf Si n cell tb off Pl Stp D0 (fun C p wp ↦ ∃ s e r, SetupBack rt Si tb off n Pl s e r ∧ D0 ++ [s] ++ [e] <+ C ∧ r.p = p ∧ r.wp = wp) :=
  fun v kind hv σ T pool wp sc a ho hst m he hK C _ hD hr hs ↦ .namedCall (h v kind hv σ T pool wp sc a n Stp ho hst m he hK)
    (fun q hx r ↦ hx.elim (fun ⟨k1, k2, hF⟩ ↦ hr _ q (.refl _) r k1 k2 (hF.elim (fun h ↦ .inl h.2) fun ⟨_, _, _, _, h, _⟩ ↦ nomatch h)) (hs _ q (.refl _) r)) (fun _ q hq r ↦ hs _ q (List.sublist_append_left _ _) r hq)
    fun s e g q hb hx r ↦ by
      have hC : C ++ [⟨m, Kraken.label! v.fill⟩] <+ C ++ [⟨m, Kraken.label! v.fill⟩] ++ [s] ++ [e] := (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
      rcases hx with ⟨k1, k2, ⟨h, -⟩ | ⟨_, _, _, me, h, -, hM, hF⟩⟩ | hx
      · cases h
      · cases h
        exact hr _ q hC r k1 k2 (.inr ⟨_, _, _, _, _, me, hM, ⟨s, e, g, hb, ((hD.trans (List.sublist_append_left _ _)).append (.refl [s])).append (.refl [e]), rfl, rfl⟩, hF⟩)
      · exact hs _ q hC r hx

end

section
variable {L : List MachineState} {Call Call' : Nat → MachineState → Prop} {Done Done' : Nat → MachineState → MachineState → Prop} {Stp Stp' : MachineState → Prop} {P P' : List MachineState → Prop}

/-- After fewer states. -/
theorem FillsTo.anti (hP : ∀ {C D}, D <+ C → P C → P D) : ∀ {k t : Nat} {C D : List MachineState}, D <+ C → FillsTo L Call Done Stp P k t C → FillsTo L Call Done Stp P k t D
  | 0, _, _, _, hd, h => hP hd h
  | _ + 1, _, _, _, hd, ⟨c, h1, h2⟩ => ⟨c, (hd.append (.refl _)).trans h1, h2.imp_right fun ⟨h3, r, h4, h5⟩ ↦
      ⟨h3, r, ((hd.append (.refl _)).append (.refl _)).trans h4, h5.imp_right fun ⟨h6, h7⟩ ↦ ⟨h6, FillsTo.anti hP ((hd.append (.refl _)).append (.refl _)) h7⟩⟩⟩

/-- `FillsTo` with weaker facts at its calls, returns, stops and end. -/
theorem FillsTo.map (h1 : ∀ t c, Call t c → Call' t c) (h2 : ∀ t c r, Done t c r → Done' t c r) (h3 : ∀ s, Stp s → Stp' s) (h4 : ∀ C, P C → P' C) :
    ∀ {k t : Nat} {C : List MachineState}, FillsTo L Call Done Stp P k t C → FillsTo L Call' Done' Stp' P' k t C
  | 0, _, _, h => h4 _ h
  | _ + 1, _, _, ⟨c, k1, k2⟩ => ⟨c, k1, k2.imp (h3 c) fun ⟨k3, r, k4, k5⟩ ↦ ⟨h1 _ c k3, r, k4, k5.imp (h3 r) fun ⟨k6, k7⟩ ↦ ⟨h2 _ c r k6, FillsTo.map h1 h2 h3 h4 k7⟩⟩⟩

/-- **The states before the chain stay before what comes after it.** -/
theorem FillsTo.keep {D1 : List MachineState} : ∀ {k t : Nat} {C : List MachineState}, D1 <+ C → FillsTo L Call Done Stp P k t C → FillsTo L Call Done Stp (fun C ↦ P C ∧ D1 <+ C) k t C
  | 0, _, _, hd, h => ⟨h, hd⟩
  | _ + 1, _, _, hd, ⟨c, k1, k2⟩ => ⟨c, k1, k2.imp_right fun ⟨k3, r, k4, k5⟩ ↦ ⟨k3, r, k4, k5.imp_right fun ⟨k6, k7⟩ ↦ ⟨k6, FillsTo.keep (hd.trans ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))) k7⟩⟩⟩

/-- **The same with each leg up to its first stop.** -/
theorem FillsTo.first (hP : ∀ C, P C → P' C) : ∀ {k t : Nat} {C : List MachineState}, FillsTo L Call Done Stp P k t C → FillsToOf firstLeg L Call Done Stp P' k t C
  | 0, _, _, h => hP _ h
  | _ + 1, _, _, h => leg_first h fun _ ⟨h1, h2⟩ ↦ ⟨h1, leg_first h2 fun _ ⟨h3, h4⟩ ↦ ⟨h3, FillsTo.first hP h4⟩⟩

end

section
variable [Host] {rt : Runtime} {Sf Si off ret t n : Nat} {cell tb : BitVec 64} {a a' : BuildArgs} {c r : MachineState}

/-- The same return for other arguments of the build with the same trace, program, memory and layout. -/
theorem WarmDone.args (h : WarmDone rt Sf cell tb off ret a t c r) (hx : ∀ x, CallArgs a t x → CallArgs a' t x) : WarmDone rt Sf cell tb off ret a' t c r := by
  obtain ⟨v, h1, h2, h3, σ, T, p, wp, sc, x, h4, h5, h6, h7⟩ := h
  exact ⟨v, h1, h2, h3, σ, T, p, wp, sc, x, h4, h5, hx x h6, h7⟩

end

section
variable [Host] {Stp : MachineState → Prop} {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sr Sp Sf : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {cd : Nat} {m0 : MachineData} {b s0 : MachineState}
    {P : List MachineState → List MachineState → Prop}

/-- **The fills of tables `t` to 5 in their order, from table `t`'s head with a pool, then `P`.** -/
theorem warm_order_to_in {μ : ChainKind} (hp : Placed code cd) (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hst : StopOk Stp a) (hSr : Sr + 8 ≤ S) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec)
    (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp) (hτ : TausFit a.layout)
    (hfs : TableFill.FillsSpecOn rt Sf cell tb sc.off Stp) (hP : PoolPlaced σ0 T pool wp cell sc m0.dmem) (htb : sc.tbs 0 = tb)
    (hP' : ∀ L {C D}, D <+ C → P L C → P L D)
    (hend : ∀ C st, (∃ g, AtT cd m0 c2126 (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 6 (freed1 a) noS) g st) → Runs Host.exe s0 st → CanIn μ b C st (fun L ↦ P L (C ++ [st]))) :
    ∀ k t C st, t + k = 6 → (t < 6 → ∃ g, AtT cd m0 (cH t) (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a) (HeadS m0)) g st) →
      (t = 6 → ∃ g, AtT cd m0 c2126 (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 6 (freed1 a) noS) g st) → Runs Host.exe s0 st →
      CanIn μ b C st (fun L ↦ FillsTo L (fun t c ↦ WarmCall Stp rt Sf cell tb sc.off (cd + 2113) a t c ∧ Runs Host.exe s0 c) (WarmDone rt Sf cell tb sc.off (cd + 2113) a)
        (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (P L) k t (C ++ [st])) := by
  have hS8 : 8 ≤ S := by omega
  intro k
  induction k with
  | zero => exact fun t C st hk _ h6 hr0 ↦ hend C st (h6 (by omega)) hr0
  | succ k ih =>
    intro t C st hk hA _ hr0
    have ht : t < 6 := by omega
    obtain ⟨g, hA⟩ := hA ht
    obtain ⟨v, hv, hf⟩ := tableKinds_at ht
    refine .next (count_step hp h hS8 hnc ht hA) fun s1 ⟨_, hA⟩ _ r1 ↦ .next (pad_step hp h hst.fail hSp hpad ht hA) fun s2 hx _ r2 ↦ ?_
    have hd : C ++ [st] <+ C ++ [st] ++ [s1] ++ [s2] := (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
    rcases hx with ⟨g, hA⟩ | hx
    swap
    · exact .pure fun L hL ↦ ⟨s2, ((List.sublist_append_left _ [s1]).append (.refl [s2])).trans hL, .inl ⟨hx, (hr0.trans r1).trans r2⟩⟩
    refine (CanIn.next (fill_walk (G := fun s ↦ ∃ wins bP l ba σ lf, AtFill none Q rt S σ0 T pool wp cell sc a cd tb m0 t wins bP l ba σ g lf s2 s) hp h hτ hS8 ht hA
      fun wins bP l ba σ lf s A ↦ .done _ ⟨wins, bP, l, ba, σ, lf, A⟩) fun s ⟨wins, bP, l, ba, σ, lf, A⟩ _ r3 ↦ ?_).mono fun L _ h ↦ FillsTo.anti (hP' _) hd h
    have hpc := A.pc
    rw [hf (·.fill)] at hpc
    have he := fill_entry h hSf ht A.sg A.row A.regs
    have hPl : PoolPlaced σ T pool wp cell { sc with lines := l } s.data.dmem :=
      hP.dispatch A.sg.past.rt (fun _ hq ↦ use_quiet h hq) (gb_same h hS8 A.sg.past)
    have hr := hfs v (kindOf t) hv σ T pool wp { sc with lines := l } (fa4 a (winsB a wins) t m0 g s.data.dmem) rfl
      ⟨hst.panic.imp_left (·.ops)⟩ s.data he
    obtain ⟨d, pc⟩ := s
    obtain ⟨h1, h2⟩ := hpc
    obtain rfl : pc = Kraken.label! v.fill := h1
    have rc := ((hr0.trans r1).trans r2).trans r3
    have hc : WarmCall Stp rt Sf cell tb sc.off (cd + 2113) a t ⟨d, Kraken.label! v.fill⟩ :=
      ⟨v, hv, rfl, h2, σ, T, pool, wp, { sc with lines := l }, fa4 a (winsB a wins) t m0 g d.dmem, htb, rfl, ⟨rfl, rfl, rfl, rfl⟩, he, hPl,
        hr.mono fun _ hx ↦ hx.imp_left fun ⟨k1, k2, hF⟩ ↦ ⟨k1, k2, fillReturn_of_post he hPl hF⟩⟩
    refine .next hr fun r hx _ r4 ↦ ?_
    rcases hx with ⟨k1, k2, hF⟩ | hx
    swap
    · exact .pure fun L hL ↦ ⟨_, (List.sublist_append_left _ _).trans hL, .inr ⟨⟨hc, rc⟩, r, hL, .inl ⟨hx, rc.trans r4⟩⟩⟩
    obtain ⟨g', hA'⟩ := A.ret h hSf ht hA (k1.trans h2) k2 hF
    refine .next (done_step hp h hSr hfree ht hA') fun s5 hx _ r5 ↦ (ih (t + 1) _ s5 (by omega) (fun h5 ↦ ?_) (fun h6 ↦ ?_) ((rc.trans r4).trans r5)).mono fun L hL h ↦
      ⟨_, ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans hL, .inr ⟨⟨hc, rc⟩, r, (List.sublist_append_left _ _).trans hL, .inr
        ⟨⟨v, hv, rfl, h2, σ, T, pool, wp, { sc with lines := l }, fa4 a (winsB a wins) t m0 g d.dmem, htb, rfl, ⟨rfl, rfl, rfl, rfl⟩, he, hPl, k1, k2, fillReturn_of_post he hPl hF⟩,
          FillsTo.anti (hP' _) (List.sublist_append_left _ _) h⟩⟩⟩
    · rcases hx with ⟨-, hx⟩ | ⟨h6, -⟩
      · exact hx
      · omega
    · rcases hx with ⟨h5, -⟩ | ⟨rfl, hx⟩
      · omega
      · exact hx

/-- `warm_order_to_in` for some path (`Can`). -/
theorem warm_order_to (hp : Placed code cd) (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hst : StopOk Stp a) (hSr : Sr + 8 ≤ S) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec)
    (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp) (hτ : TausFit a.layout)
    (hfs : TableFill.FillsSpecOn rt Sf cell tb sc.off Stp) (hP : PoolPlaced σ0 T pool wp cell sc m0.dmem) (htb : sc.tbs 0 = tb)
    (hP' : ∀ L {C D}, D <+ C → P L C → P L D)
    (hend : ∀ C st, (∃ g, AtT cd m0 c2126 (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 6 (freed1 a) noS) g st) → Runs Host.exe s0 st → Can b C st (fun L ↦ P L (C ++ [st]))) :
    ∀ k t C st, t + k = 6 → (t < 6 → ∃ g, AtT cd m0 (cH t) (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a) (HeadS m0)) g st) →
      (t = 6 → ∃ g, AtT cd m0 c2126 (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 6 (freed1 a) noS) g st) → Runs Host.exe s0 st →
      Can b C st (fun L ↦ FillsTo L (fun t c ↦ WarmCall Stp rt Sf cell tb sc.off (cd + 2113) a t c ∧ Runs Host.exe s0 c) (WarmDone rt Sf cell tb sc.off (cd + 2113) a)
        (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (P L) k t (C ++ [st])) :=
  warm_order_to_in (μ := .path) hp h hst hSr hSf hfree hnc hSp hpad hτ hfs hP htb hP' hend

/-- **The six fills in their order from 2009 with a pool**, then `P`. -/
theorem warm_order_to2009_in {μ : ChainKind} {st : MachineState} (hp : Placed code cd) (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hst : StopOk Stp a) (hSr : Sr + 8 ≤ S) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec)
    (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp) (hτ : TausFit a.layout) {off : Nat} (ho : sc.off = off)
    (hfs : TableFill.FillsSpecOn rt Sf cell tb off Stp) (hP : PoolPlaced σ0 T pool wp cell sc m0.dmem) (htb : sc.tbs 0 = tb)
    (hL : a.LanesHeld) (hmem : 0 < a.mem.len) (hx : At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0 st)
    (hP' : ∀ L {C D}, D <+ C → P L C → P L D)
    (hend : ∀ C st, (∃ g, AtT cd m0 c2126 (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 6 (freed1 a) noS) g st) → Runs Host.exe s0 st → CanIn μ b C st (fun L ↦ P L (C ++ [st]))) {C : List MachineState} (hr0 : Runs Host.exe s0 st) :
    CanIn μ b C st (fun L ↦ Stp st ∨ FillsTo L (fun t c ↦ WarmCall Stp rt Sf cell tb off (cd + 2113) a t c ∧ Runs Host.exe s0 c) (WarmDone rt Sf cell tb off (cd + 2113) a)
      (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (P L) 6 0 (C ++ [st])) := by
  subst ho
  have hS8 : 8 ≤ S := by omega
  rcases start_at h hL hS8 hmem hx with hx | ⟨g, hA⟩
  · exact .pure fun _ _ ↦ .inl hx
  refine .next (start_step hp h hSr hfree hA) fun s ⟨g, hA⟩ _ r1 ↦ .next (f1_step hp h hL hSr hfree hA) fun s ⟨g, hA⟩ _ r2 ↦ .next (f2_step hp h hS8 hA) fun s ⟨g, hA⟩ _ r3 ↦ ?_
  exact (warm_order_to_in hp h hst hSr hSf hfree hnc hSp hpad hτ hfs hP htb hP' hend 6 0 _ s rfl (fun _ ↦ ⟨g, hA⟩) (fun h ↦ absurd h (by decide)) (((hr0.trans r1).trans r2).trans r3)).mono fun L _ h ↦
    .inr (FillsTo.anti (hP' _) (((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)) h)

/-- `warm_order_to2009_in` for some path (`Can`). -/
theorem warm_order_to2009 {st : MachineState} (hp : Placed code cd) (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hst : StopOk Stp a) (hSr : Sr + 8 ≤ S) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec)
    (hSp : Sp + 8 ≤ S) (hpad : PaddingKeptSpec rt Sp) (hτ : TausFit a.layout) {off : Nat} (ho : sc.off = off)
    (hfs : TableFill.FillsSpecOn rt Sf cell tb off Stp) (hP : PoolPlaced σ0 T pool wp cell sc m0.dmem) (htb : sc.tbs 0 = tb)
    (hL : a.LanesHeld) (hmem : 0 < a.mem.len) (hx : At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0 st)
    (hP' : ∀ L {C D}, D <+ C → P L C → P L D)
    (hend : ∀ C st, (∃ g, AtT cd m0 c2126 (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 6 (freed1 a) noS) g st) → Runs Host.exe s0 st → Can b C st (fun L ↦ P L (C ++ [st]))) {C : List MachineState} (hr0 : Runs Host.exe s0 st) :
    Can b C st (fun L ↦ Stp st ∨ FillsTo L (fun t c ↦ WarmCall Stp rt Sf cell tb off (cd + 2113) a t c ∧ Runs Host.exe s0 c) (WarmDone rt Sf cell tb off (cd + 2113) a)
      (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (P L) 6 0 (C ++ [st])) :=
  warm_order_to2009_in (μ := .path) hp h hst hSr hSf hfree hnc hSp hpad hτ ho hfs hP htb hL hmem hx hP' hend hr0

end

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt : Runtime} {S Sr Sp Sf Si off n cd : Nat} {σ0 : RtState} {tb : BitVec 64}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp0 : BitVec 64} {line0 : BitVec 64 × Nat} {m0 : MachineData}
  {Stp : MachineState → Prop} {b s0 : MachineState} {P : List MachineState → List MachineState → Prop} (hp : Placed code cd)
  (C : ColdIn rt S σ0 tb off prog img steps a n pool wp0 line0 m0) (hst : StopOk Stp (onFoot a m0)) (hSf : Sf + 8 ≤ S)
  (hτ : TausFit a.layout) (hSr : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec) (hSp : Sp + 8 ≤ S)
  (hpad : PaddingKeptSpec rt Sp) (hmem : 0 < a.mem.len)
  (hcf : TableFill.ColdFillsSpecS rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (Disp.PlAt tb off) Stp)
  (hfs : TableFill.FillsSpecS rt Sf (tb + addrOf workerIdDtpoffLabel) tb off)
include hp C hst hSf hτ hSr hfree hnc hSp hpad hmem hcf hfs

/-- **The fills of tables `t` to 5 in their order, from table `t`'s head with no pool, then `P`**, for a chain in which each fill's call goes on by `hstep`. `J C p wp`: what the step gives after a fill that set the pool `p`, `wp` up, on the states `C` that are named by then. `Pm p wp`: the end with that pool; `hQ`: with
`J` it gives `P`. With one thread no fill sets a pool up, so this is for two threads or more, or for a `P` that says nothing. -/
theorem ColdIn.order_by_in {μ : ChainKind} {D0 : List MachineState} {J : List MachineState → BitVec 64 → BitVec 64 → Prop} {Pm : BitVec 64 → BitVec 64 → List MachineState → List MachineState → Prop}
  (hstep : ColdFillStep μ b rt Sf Si n (tb + addrOf workerIdDtpoffLabel) tb off (Disp.PlAt tb off) Stp D0 J) (hn2 : 2 ≤ n ∨ ∀ L C, P L C)
  (hP' : ∀ L {C D}, D <+ C → P L C → P L D)
  (hPm : ∀ p wp L {C D}, D <+ C → Pm p wp L C → Pm p wp L D) (hQ : ∀ p wp C1 L C, J C1 p wp → C1 <+ C → Pm p wp L C → P L C)
  (hend : ∀ p wp D st, (∃ line, MovedAt S σ0 (lineBlock line0 :: freed1 a) tb off prog img steps a.freeLanes n line m0 fun σn p' wp' sc m1 ↦ p' = p ∧ wp' = wp ∧
    ∃ g, AtT cd m1 c2126 (PS4 none Q rt S σn n p' wp' (tb + addrOf workerIdDtpoffLabel) sc (onFoot a.freeLanes m1) cd tb m1 6 [] noS) g st) → Runs Host.exe s0 st → CanIn μ b D st (fun L ↦ Pm p wp L (D ++ [st]))) : ∀ k t D st, D0 <+ D ++ [st] → t + k = 6 → (t < 6 → ∃ g, AtT cd m0 (cH t) (PS4 (some n) Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0)
      (onFoot a m0) cd tb m0 t (freed1 a) (HeadS m0)) g st) → (t < 6 ∨ ∀ L C, P L C) → Runs Host.exe s0 st →
    CanIn μ b D st (fun L ↦ FillsTo L (fun t c ↦ (ColdCall Stp rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c ∨
        WarmCall Stp rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c) ∧ Runs Host.exe s0 c)
      (fun t c r ↦ ColdDone rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c r ∨ WarmDone rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c r)
      (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (P L) k t (D ++ [st])) := by
  have h := C.start.buildPre
  have hS8 := C.start.eight
  intro k
  induction k with
  | zero => exact fun _ _ _ _ hk _ ht _ ↦ ht.elim (fun ht ↦ absurd hk (by omega)) fun hT ↦ .pure fun _ _ ↦ hT _ _
  | succ k ih =>
    intro t D st hD0 hk hA _ hr0
    have ht : t < 6 := by omega
    obtain ⟨g, hA⟩ := hA ht
    obtain ⟨v, hv, hf⟩ := tableKinds_at ht
    refine .next (count_step hp h hS8 hnc ht hA) fun s1 ⟨_, hA⟩ _ r1 ↦ .next (pad_step hp h hst.fail hSp hpad ht hA) fun s2 hx _ r2 ↦ ?_
    have hd : D ++ [st] <+ D ++ [st] ++ [s1] ++ [s2] := (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
    rcases hx with ⟨g, hA⟩ | hx
    swap
    · exact .pure fun L hL ↦ ⟨s2, ((List.sublist_append_left _ [s1]).append (.refl [s2])).trans hL, .inl ⟨hx, (hr0.trans r1).trans r2⟩⟩
    refine (CanIn.next (fill_walk (G := fun s ↦ ∃ wins bP l ba σ lf, AtFill (some n) Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0) (onFoot a m0)
      cd tb m0 t wins bP l ba σ g lf s2 s) hp h hτ hS8 ht hA fun wins bP l ba σ lf s A ↦ .done _ ⟨wins, bP, l, ba, σ, lf, A⟩) fun s ⟨wins, bP, l, ba, σ, lf, A⟩ _ r3 ↦ ?_).mono
        fun L _ h ↦ FillsTo.anti (hP' _) hd h
    have hpc := A.pc
    rw [hf (·.fill)] at hpc
    have he := fill_entry h hSf ht A.sg A.row A.regs
    have hK := C.fill hSf ht A.sg A.regs A.row
    have hr := hcf v (kindOf t) hv σ 1 pool wp0 { coldScratch tb off line0 with lines := l }
      (fa4 (onFoot a m0) (winsB (onFoot a m0) wins) t m0 g s.data.dmem) n Stp rfl ⟨hst.panic.imp_left (·.ops)⟩ s.data he hK
    have hr : Eventually (step1 Host.exe) (fun e ↦ (e.pc = retOf s.data ∧ rspOf e.data = rspOf s.data + 8#64 ∧ ColdPost ⟨rt, Sf, σ, 1, pool, wp0, tb + addrOf workerIdDtpoffLabel, tb,
        { coldScratch tb off line0 with lines := l }, kindOf t, fa4 (onFoot a m0) (winsB (onFoot a m0) wins) t m0 g s.data.dmem, s.data, some n⟩ n Si (Disp.PlAt tb off) e.data) ∨ Stp e)
        ⟨s.data, Kraken.label! v.fill⟩ := hr.mono fun _ hx ↦ hx.imp_right (·.elim id id)
    obtain ⟨d, pc⟩ := s
    obtain ⟨h1, h2⟩ := hpc
    obtain rfl : pc = Kraken.label! v.fill := h1
    have rc := ((hr0.trans r1).trans r2).trans r3
    have hc : ColdCall Stp rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n ⟨d, Kraken.label! v.fill⟩ :=
      ⟨v, hv, rfl, h2, σ, pool, wp0, { coldScratch tb off line0 with lines := l }, fa4 (onFoot a m0) (winsB (onFoot a m0) wins) t m0 g d.dmem, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, he, hK, hr⟩
    refine hstep v (kindOf t) hv σ 1 pool wp0 { coldScratch tb off line0 with lines := l } (fa4 (onFoot a m0) (winsB (onFoot a m0) wins) t m0 g d.dmem) rfl ⟨hst.panic.imp_left (·.ops)⟩ d he hK _ _
      (hD0.trans hd) (fun C' r hC' r4 k1 k2 hF ↦ ?_) fun C' r hC' r4 hx ↦ ?_
    swap
    · exact .pure fun L hL ↦ ⟨_, (hC'.trans (List.sublist_append_left _ _)).trans hL, .inr ⟨⟨.inl hc, rc⟩, r, (hC'.append (.refl [r])).trans hL, .inl ⟨hx, rc.trans r4⟩⟩⟩
    have hdone : ColdDone rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n ⟨d, Kraken.label! v.fill⟩ r :=
      ⟨v, hv, rfl, h2, σ, pool, wp0, { coldScratch tb off line0 with lines := l }, fa4 (onFoot a m0) (winsB (onFoot a m0) wins) t m0 g d.dmem, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, he, hK, k1, k2, hF.post⟩
    -- the rest of the tables from the next head at `s5`
    have fin : ∀ {s5 : MachineState} {L : List MachineState}, C' ++ [r] ++ [s5] <+ L →
        FillsTo L (fun t c ↦ (ColdCall Stp rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c ∨
          WarmCall Stp rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c) ∧ Runs Host.exe s0 c)
          (fun t c r ↦ ColdDone rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c r ∨ WarmDone rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c r)
          (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (P L) k (t + 1) (C' ++ [r] ++ [s5]) →
        FillsTo L (fun t c ↦ (ColdCall Stp rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c ∨
          WarmCall Stp rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c) ∧ Runs Host.exe s0 c)
          (fun t c r ↦ ColdDone rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c r ∨ WarmDone rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c r)
          (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (P L) (k + 1) t (D ++ [st] ++ [s1] ++ [s2]) := fun hL h ↦
      ⟨_, ((hC'.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)).trans hL, .inr ⟨⟨.inl hc, rc⟩, r, ((hC'.append (.refl [r])).trans (List.sublist_append_left _ _)).trans hL,
        .inr ⟨.inl hdone, FillsTo.anti (hP' _) ((hC'.append (.refl [r])).trans (List.sublist_append_left _ _)) h⟩⟩⟩
    rcases hF with ⟨hn, hF⟩ | ⟨σ1, σ', p, wp, m, me, M, hJ, hF⟩
    · obtain ⟨g', hA'⟩ := A.ret h hSf ht hA (k1.trans h2) k2 hF
      -- the last fill, KECCAK's, dispatches, so with two threads the pool is there after it
      have h5 : t + 1 < 6 ∨ ∀ L C, P L C := hn2.imp_left fun hn2 ↦ by
        by_contra ht5
        obtain rfl : t = 5 := by omega
        rcases hn with hn | hn
        · omega
        · have := A.sg.steps_ge
          have hn : stepsOf (onFoot a m0) ≤ 32 := hn
          omega
      refine .next (done_step hp h hSr hfree ht hA') fun s5 hx _ r5 ↦ (ih (t + 1) _ s5 (hD0.trans ((hd.trans (List.sublist_append_left _ _)).trans (hC'.trans ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))) (by omega) (fun h5 ↦ ?_) h5 ((rc.trans r4).trans r5)).mono fun L hL h ↦ fin hL h
      rcases hx with ⟨-, hx⟩ | ⟨h6, -⟩
      · exact hx
      · omega
    · obtain ⟨d', V⟩ := C.restart hSf ht A.sg A.regs M fun _ _ _ _ _ _ h ↦ h
      have W := V.start
      obtain ⟨g', hA'⟩ := C.ret_made hSf ht A M V hF hA hmem (k1.trans h2) k2
      refine .next (done_step hp W.buildPre hSr hfree ht hA') fun s5 hx _ r5 ↦ ((warm_order_to_in (Q := Q) (Sf := Sf) hp W.buildPre (stopOk_freed hst) hSr hSf hfree hnc hSp hpad hτ (hfs.on _) W.placed W.tbs (hPm p wp)
        (fun D st h ↦ hend p wp D st ⟨l 0, _, movedRt σ0 σ1 σ' (lineBlock line0 :: freed1 a) (lineBlock (l 0)), p, wp, setUpScratches σ' off (l 0), { m0 with dmem := d' }, rfl, rfl,
          congrFun (C.startG_same V) 16, V.keeps, V.start, rfl, rfl, h⟩) k (t + 1) _ s5 (by omega) (fun h5 ↦ ?_) (fun h6 ↦ ?_) ((rc.trans r4).trans r5)).mono fun L hL h ↦ fin hL ((h.keep (.refl _)).map (fun _ _ h ↦ ⟨.inr (h.1.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩), h.2⟩)
          (fun _ _ _ h ↦ .inr (h.args fun _ h ↦ ⟨h.trace, h.prog, h.mem, h.height⟩)) (fun _ h ↦ h) fun _ h ↦ hQ p wp C' L _ hJ (((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans h.2) h.1))
      · rcases hx with ⟨-, hx⟩ | ⟨h6, -⟩
        · exact hx
        · omega
      · rcases hx with ⟨h5, -⟩ | ⟨rfl, hx⟩
        · omega
        · exact hx

/-- **The fills of tables `t` to 5 in their order, from table `t`'s head with no pool, then `P`.** After the fill that sets the pool up the calls are those with a pool. With one thread no fill
sets a pool up, so this is for two threads or more, or for a `P` that says nothing. -/
theorem ColdIn.order_to_in {μ : ChainKind} (hn2 : 2 ≤ n ∨ ∀ L C, P L C)
  (hP' : ∀ L {C D}, D <+ C → P L C → P L D)
  (hend : ∀ D st, (∃ line, MovedAt S σ0 (lineBlock line0 :: freed1 a) tb off prog img steps a.freeLanes n line m0 fun σn p wp sc m1 ↦
    ∃ g, AtT cd m1 c2126 (PS4 none Q rt S σn n p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a.freeLanes m1) cd tb m1 6 [] noS) g st) → Runs Host.exe s0 st → CanIn μ b D st (fun L ↦ P L (D ++ [st]))) : ∀ k t D st, t + k = 6 → (t < 6 → ∃ g, AtT cd m0 (cH t) (PS4 (some n) Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0)
      (onFoot a m0) cd tb m0 t (freed1 a) (HeadS m0)) g st) → (t < 6 ∨ ∀ L C, P L C) → Runs Host.exe s0 st →
    CanIn μ b D st (fun L ↦ FillsTo L (fun t c ↦ (ColdCall Stp rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c ∨
        WarmCall Stp rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c) ∧ Runs Host.exe s0 c)
      (fun t c r ↦ ColdDone rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c r ∨ WarmDone rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c r)
      (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (P L) k t (D ++ [st])) :=
  fun k t D st ↦ C.order_by_in (D0 := []) (J := fun _ _ _ ↦ True) (Pm := fun _ _ ↦ P) hp hst hSf hτ hSr hfree hnc hSp hpad hmem hcf hfs (.of_spec hcf) hn2 hP' (fun _ _ ↦ hP') (fun _ _ _ _ _ _ _ h ↦ h)
    (fun _ _ D st ⟨line, h⟩ ↦ hend D st ⟨line, h.imp fun _ _ _ _ _ ⟨_, _, h⟩ ↦ h⟩) k t D st (List.nil_sublist _)

/-- `order_to_in` for some path (`Can`). -/
theorem ColdIn.order_to (hn2 : 2 ≤ n ∨ ∀ L C, P L C)
  (hP' : ∀ L {C D}, D <+ C → P L C → P L D)
  (hend : ∀ D st, (∃ line, MovedAt S σ0 (lineBlock line0 :: freed1 a) tb off prog img steps a.freeLanes n line m0 fun σn p wp sc m1 ↦
    ∃ g, AtT cd m1 c2126 (PS4 none Q rt S σn n p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a.freeLanes m1) cd tb m1 6 [] noS) g st) → Runs Host.exe s0 st → Can b D st (fun L ↦ P L (D ++ [st]))) : ∀ k t D st, t + k = 6 → (t < 6 → ∃ g, AtT cd m0 (cH t) (PS4 (some n) Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0)
      (onFoot a m0) cd tb m0 t (freed1 a) (HeadS m0)) g st) → (t < 6 ∨ ∀ L C, P L C) → Runs Host.exe s0 st →
    Can b D st (fun L ↦ FillsTo L (fun t c ↦ (ColdCall Stp rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c ∨
        WarmCall Stp rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c) ∧ Runs Host.exe s0 c)
      (fun t c r ↦ ColdDone rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c r ∨ WarmDone rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c r)
      (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (P L) k t (D ++ [st])) :=
  ColdIn.order_to_in (μ := .path) hp C hst hSf hτ hSr hfree hnc hSp hpad hmem hcf hfs hn2 hP' hend

/-- **The six fills in their order from 2009 with no pool, then `P`**, with the step at each fill's call free (`order_by_in`). -/
theorem ColdIn.order_by2009_in {μ : ChainKind} {D0 : List MachineState} {J : List MachineState → BitVec 64 → BitVec 64 → Prop} {Pm : BitVec 64 → BitVec 64 → List MachineState → List MachineState → Prop}
  (hstep : ColdFillStep μ b rt Sf Si n (tb + addrOf workerIdDtpoffLabel) tb off (Disp.PlAt tb off) Stp D0 J) (h2 : 2 ≤ n)
  (hP' : ∀ L {C D}, D <+ C → P L C → P L D)
  (hPm : ∀ p wp L {C D}, D <+ C → Pm p wp L C → Pm p wp L D) (hQ : ∀ p wp C1 L C, J C1 p wp → C1 <+ C → Pm p wp L C → P L C)
  (hend : ∀ p wp D st, (∃ line, MovedAt S σ0 (lineBlock line0 :: freed1 a) tb off prog img steps a.freeLanes n line m0 fun σn p' wp' sc m1 ↦ p' = p ∧ wp' = wp ∧
    ∃ g, AtT cd m1 c2126 (PS4 none Q rt S σn n p' wp' (tb + addrOf workerIdDtpoffLabel) sc (onFoot a.freeLanes m1) cd tb m1 6 [] noS) g st) → Runs Host.exe s0 st → CanIn μ b D st (fun L ↦ Pm p wp L (D ++ [st]))) {st : MachineState} (hL : a.LanesHeld)
    (hx : At2009 (some n) Stp Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0) (onFoot a m0) cd tb m0 st) {D : List MachineState}
    (hD0 : D0 <+ D ++ [st]) (hr0 : Runs Host.exe s0 st) :
    CanIn μ b D st (fun L ↦ Stp st ∨ FillsTo L (fun t c ↦ (ColdCall Stp rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c ∨
        WarmCall Stp rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c) ∧ Runs Host.exe s0 c)
      (fun t c r ↦ ColdDone rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c r ∨ WarmDone rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c r)
      (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (P L) 6 0 (D ++ [st])) := by
  have h := C.start.buildPre
  have hS8 := C.start.eight
  rcases start_at h hL hS8 hmem hx with hx | ⟨g, hA⟩
  · exact .pure fun _ _ ↦ .inl hx
  refine .next (start_step hp h hSr hfree hA) fun s ⟨g, hA⟩ _ r1 ↦ .next (f1_step hp h hL hSr hfree hA) fun s ⟨g, hA⟩ _ r2 ↦ .next (f2_step hp h hS8 hA) fun s ⟨g, hA⟩ _ r3 ↦ ?_
  exact (C.order_by_in hp hst hSf hτ hSr hfree hnc hSp hpad hmem hcf hfs hstep (.inl h2) hP' hPm hQ hend 6 0 _ s
    (hD0.trans (((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _))) rfl (fun _ ↦ ⟨g, hA⟩) (.inl (by decide)) (((hr0.trans r1).trans r2).trans r3)).mono fun L _ h ↦
    .inr (FillsTo.anti (hP' _) (((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)) h)

/-- **The six fills in their order from 2009 with no pool, then `P`.** -/
theorem ColdIn.order_to2009_in {μ : ChainKind} (h2 : 2 ≤ n)
  (hP' : ∀ L {C D}, D <+ C → P L C → P L D)
  (hend : ∀ D st, (∃ line, MovedAt S σ0 (lineBlock line0 :: freed1 a) tb off prog img steps a.freeLanes n line m0 fun σn p wp sc m1 ↦
    ∃ g, AtT cd m1 c2126 (PS4 none Q rt S σn n p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a.freeLanes m1) cd tb m1 6 [] noS) g st) → Runs Host.exe s0 st → CanIn μ b D st (fun L ↦ P L (D ++ [st]))) {st : MachineState} (hL : a.LanesHeld)
    (hx : At2009 (some n) Stp Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0) (onFoot a m0) cd tb m0 st) {D : List MachineState}
    (hr0 : Runs Host.exe s0 st) :
    CanIn μ b D st (fun L ↦ Stp st ∨ FillsTo L (fun t c ↦ (ColdCall Stp rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c ∨
        WarmCall Stp rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c) ∧ Runs Host.exe s0 c)
      (fun t c r ↦ ColdDone rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c r ∨ WarmDone rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c r)
      (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (P L) 6 0 (D ++ [st])) :=
  C.order_by2009_in (D0 := []) (J := fun _ _ _ ↦ True) (Pm := fun _ _ ↦ P) hp hst hSf hτ hSr hfree hnc hSp hpad hmem hcf hfs (.of_spec hcf) h2 hP' (fun _ _ ↦ hP') (fun _ _ _ _ _ _ _ h ↦ h)
    (fun _ _ D st ⟨line, h⟩ ↦ hend D st ⟨line, h.imp fun _ _ _ _ _ ⟨_, _, h⟩ ↦ h⟩) hL hx (List.nil_sublist _) hr0

/-- `order_to2009_in` for some path (`Can`). -/
theorem ColdIn.order_to2009 (h2 : 2 ≤ n)
  (hP' : ∀ L {C D}, D <+ C → P L C → P L D)
  (hend : ∀ D st, (∃ line, MovedAt S σ0 (lineBlock line0 :: freed1 a) tb off prog img steps a.freeLanes n line m0 fun σn p wp sc m1 ↦
    ∃ g, AtT cd m1 c2126 (PS4 none Q rt S σn n p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a.freeLanes m1) cd tb m1 6 [] noS) g st) → Runs Host.exe s0 st → Can b D st (fun L ↦ P L (D ++ [st]))) {st : MachineState} (hL : a.LanesHeld)
    (hx : At2009 (some n) Stp Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0) (onFoot a m0) cd tb m0 st) {D : List MachineState}
    (hr0 : Runs Host.exe s0 st) :
    Can b D st (fun L ↦ Stp st ∨ FillsTo L (fun t c ↦ (ColdCall Stp rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c ∨
        WarmCall Stp rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c) ∧ Runs Host.exe s0 c)
      (fun t c r ↦ ColdDone rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t n c r ∨ WarmDone rt Sf (tb + addrOf workerIdDtpoffLabel) tb off (cd + 2113) a t c r)
      (fun s ↦ Stp s ∧ Runs Host.exe s0 s) (P L) 6 0 (D ++ [st])) :=
  ColdIn.order_to2009_in (μ := .path) hp C hst hSf hτ hSr hfree hnc hSp hpad hmem hcf hfs h2 hP' hend hL hx hr0

end

end

#guard_axioms warm_order_to
#guard_axioms warm_order_to_in
#guard_axioms ColdIn.order_to2009
#guard_axioms ColdIn.order_to2009_in
#guard_axioms ColdIn.order_by2009_in
#guard_axioms ColdFillStep.of_call

end ProverAsm.Layout.X64.Build.S4
