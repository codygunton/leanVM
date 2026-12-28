module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.A3
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.GenEvent

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(a)`, its event

`Event::Unwritten(aa)` pushed (`GA0`, `GA`, `GenEvent`), then `J` (7620) with `a`'s state code
(R14, ghost 68). `written_a`: from either entry to `J`, or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (wordAt_lt toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell CellState)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- A ghost's `u32` truncation's low byte. -/
theorem trunc_low8 [Kraken.Labels] {env : Env} (j : Nat) :
    ((Sym.un .trunc .W32 (.var j)).eval env).toNat % 256 = (env.vars j).toNat % 256 := by
  simp only [Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  omega

/-- **From `GA`**: the event pushed, `J`. -/
theorem from_GA (Y : r.Run ρ) (P : r.Pre)
    (hev : r.s.observe r.aa = ((r.s.slot r.aa).1, (r.s.slot r.aa).2.event (.unwritten r.aa)))
    (hA : AtP k r GA (fun g d ↦ QS r (r.s.slot r.aa).2 g d ∧ XA r g) g st) (hp : Placed code k) :
    Eventually ρ.tr (TA ρ k r) st := by
  obtain ⟨hQS, hX⟩ := hA.p
  have hg := hQS.1
  have hx : Lo32 ((GA.envAt k g st.data).vars 12) r.aa := lo_aa P hA
  refine At2.walkE Y.ok hp hA (Y.cut_ev hQS rfl) wGA ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have wr := wr_ev
  have hg' : r.Gh (gOf [(64, .un .trunc .W32 (.var 68))] (GA.envAt k g st.data)) :=
    gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  refine .done _ (.inl ⟨_, AtP.pushEvent (σ := [(64, .un .trunc .W32 (.var 68))]) P hA hQS
    GA_ok J_ok rfl hm hpc ok_GA_J.1 ⟨rfl, rfl, rfl, rfl⟩ wr.1 wr.2.1 wr.2.2.1 wr.2.2.2.1
    (x := r.aa) (by rw [trunc32_eval hx, toNat_ofNat_lt (by have := hx.lt; omega)]) hx.lt
    fun M2 ↦ ⟨hg', by rw [hev]; exact M2, ?_⟩⟩)
  show ((Sym.un .trunc .W32 (.var 68)).eval (GA.envAt k g st.data)).toNat % 256 = _
  rw [trunc_low8, envAt_vars, hX, hev]

/-- **From `GA0`**: to the event's slot (`GA`). -/
theorem from_GA0 (Y : r.Run ρ) (P : r.Pre)
    (hev : r.s.observe r.aa = ((r.s.slot r.aa).1, (r.s.slot r.aa).2.event (.unwritten r.aa)))
    (hA : AtP k r GA0 (fun g d ↦ QE r (r.s.slot r.aa).2 g d ∧ XA r g) g st) (hp : Placed code k) :
    Eventually ρ.tr (TA ρ k r) st := by
  obtain ⟨hQE, hX⟩ := hA.p
  refine At2.walkE Y.ok hp hA (Y.cut0 hQE.1 rfl) wGA0 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact from_GA Y P hev (AtP.toEvent P hA hQE GA0_ok GA_ok rfl hm hpc ok_GA0_GA.1
    wr_none.2.2.2.2.2.2.2.2.2.2.2.2.1 fun d h ↦ ⟨h, by
      show (gOf σev (GA0.envAt k g st.data) 68).toNat % 256 = _
      rw [gOf_var rfl]; exact hX⟩) hp

/-- **`written(a)`**: from 6275 (`a` in the first own range) or 6287 (not), `J` with the machine
`observe(aa)` leaves, or a stop entry. -/
theorem written_a (Y : r.Run ρ) (hp : Placed code k) (hO : OverE ρ r.c.rt r.c.S) {align : Nat}
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32
      align r.c.rt r.c.S)
    (P : r.Pre) {B : Cut2} (hB : B = E1 ∧ inRange r.s.seg.own.1 r.aa = true ∨
      B = E2 ∧ inRange r.s.seg.own.1 r.aa = false) :
    Eventually ρ.tr (TA ρ k r) ⟨r.m, Host.addrOf (k + B.i)⟩ := by
  have hg := PC.gE_gh P
  have M : MulMid r.c r.aa r.ab r.ac r.s r.m := P.pre.toMulMid
  have hCA : ∀ {g' st'}, AtP k r CA (QC r r.s r.aa) g' st' → Eventually ρ.tr (TA ρ k r) st' :=
    fun hA ↦ from_CA Y hp hG P hA fun hev hA' ↦ from_GA0 Y P hev hA' hp
  rcases hB with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · exact from_E1 Y hp P (PC.entry_at P (.inl rfl) (Q := QE1 r) ⟨hg, M, h1⟩)
      fun hA ↦ from_PA1 Y hp P hA fun hA' ↦ from_CA1 Y hp P hA'
  · exact from_E2 Y hp hO P (PC.entry_at P (.inr rfl) (Q := QE2 r) ⟨hg, M, h1⟩) (fun _ h ↦ .inr h)
      (fun hA ↦ from_PA2 Y hp P hA hCA) fun hA ↦ from_OA Y hp P hA hCA

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
