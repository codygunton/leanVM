module

public import ProverX64V3Clmul.Ntt.Transform.WpRows
public import ProverX64V3Clmul.Ntt.Transform.PoGathered
import ProverAsm.Heavy

/-!
# `transform`: the first pass on a lane-major message, its rows and its record

The first gathered pass can read the message in lane blocks (`Call.gjob`). It writes the whole window, and does not read
it.

- `Call.gjob_byte`: a claim's byte of the window is the codeword's before the layers from the pass's last one on.
- `Call.rows_of_bytes`: the window's bytes give `Call.RowsAt`.
- `Call.MemAt.lateP`: memory before the pass, as the record between two passes (`Call.LateP`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs ProverAsm.Contract.Commit.Equiv
open LeanVM.Parameters
open ProverX64V3Clmul.Ntt.GatheredRun

set_option Elab.async false

@[expose] public section

/-- The rows that the first pass leaves: those before the layers from its last one on. -/
def Call.laneOut (c : Call) (q l : Nat) : K := beforeDeepAt c.a.N c.a.start (c.a.start + c.passG) c.a.lane q l

end

public section

section
variable [Host] {c : Call} {ev tb : BitVec 64} {stream : Bool} {d d0 : DataMem}

/-- **The bytes of the window that hold the rows.** -/
theorem Call.rows_of_bytes (hp : Pre c) {s : Nat}
    (h : ∀ b < 8 * (c.a.windowRows * c.a.numNtts), d.get? (c.a.w + BitVec.ofNat 64 b) =
      some ((beforeDeepAt c.a.N c.a.start s c.a.lane (c.a.firstRow + b / 8 / c.a.numNtts)
        (b / 8 % c.a.numNtts)).toBytes.getD (b % 8) 0)) : c.RowsAt s d := by
  intro r hr l hln i hi
  have hn := hp.num_pos
  have hle : (r + 1) * c.a.numNtts ≤ c.a.windowRows * c.a.numNtts := Nat.mul_le_mul_right _ hr
  rw [Nat.succ_mul] at hle
  have h8 : i < 8 := by
    rw [lane_length] at hi
    exact hi
  have hx := h (8 * (r * c.a.numNtts + l) + i) (by omega)
  rw [show (8 * (r * c.a.numNtts + l) + i) / 8 = r * c.a.numNtts + l by omega,
    show (8 * (r * c.a.numNtts + l) + i) % 8 = i by omega, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hln,
    Nat.add_comm (r * c.a.numNtts) l, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hln, Nat.zero_add,
    Nat.add_comm l] at hx
  unfold Call.wordAddr off
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

/-- The pass's last layer is one of the domain's. -/
theorem Pre.passG_le (hp : Pre c) : c.a.start + c.passG ≤ c.a.N ∧ c.a.N ≤ 63 := by
  obtain ⟨_, _, -, -, -, -, hsN, hN63, -⟩ := hp.args
  have hds : planDeepStart c.T c.a.N c.a.numNtts c.a.start ≤ c.a.N := planDeepStart_le hsN
  have hG : c.passG ≤ planDeepStart c.T c.a.N c.a.numNtts c.a.start - c.a.start := Nat.min_le_left _ _
  exact ⟨by omega, hN63⟩

/-- **A byte that a claim of the pass writes**: the pass's layers on the message's lanes. -/
theorem Call.gjob_byte (hp : Pre c) {cl : Claim} {b : Nat} (hb : b < 8 * (c.a.windowRows * c.a.numNtts))
    (h1 : cl.start ≤ (c.gjob ev tb stream).task b) (h2 : (c.gjob ev tb stream).task b < cl.stop) :
    ((c.gjob ev tb stream).eff cl d0).get? (c.a.w + BitVec.ofNat 64 b) =
      some ((c.laneOut (c.a.firstRow + b / 8 / c.a.numNtts) (b / 8 % c.a.numNtts)).toBytes.getD (b % 8) 0) := by
  have hb' : b < (c.gjob ev tb stream).winLen := hb
  have e := GJob.eff_byte (y := c.gjob ev tb stream) hp.window_nw cl d0 hb'
  rw [loopEff_in _ (GJob.own_lane hp.passGp_ok hb') h1 h2] at e
  refine e.trans ?_
  obtain ⟨hG, hN⟩ := hp.passG_le
  have hn := hp.num_pos
  have hrow : b / 8 / c.a.numNtts < c.a.windowRows := by
    rw [Nat.div_lt_iff_lt_mul hn]
    omega
  have hq : c.a.firstRow + b / 8 / c.a.numNtts < 2 ^ c.a.N := by
    have := hp.window_blocks.2.2.2
    omega
  have hx := transformLanes_G c.a.N c.a.start (c.a.start + c.passG) c.a.firstRow c.a.numNtts (Nat.le_add_right _ _) hG
    hN c.a.msg.toArray c.a.nLanes (fun _ _ => 0) _ (b / 8 % c.a.numNtts) hq
  rw [Nat.add_sub_cancel_left] at hx
  exact congrArg (fun v : K => some (v.toBytes.getD (b % 8) 0)) hx

omit [Host] in
/-- The owner of a byte is one of the pass's tasks. -/
theorem Call.gjob_task (hrl : ReadsLanes c.T c.a.N c.a.numNtts c.a.start) (b : Nat) :
    (c.gjob ev tb stream).task b < c.passStep / 8 := by
  have h8 := Call.eight_le_step hrl
  have hd : 8 ∣ c.passStep := by
    have h3 : 3 ≤ c.a.N - c.a.start - c.passG := hrl.2.2
    exact Nat.pow_dvd_pow 2 h3
  show (c.gjob ev tb stream).row b % c.passStep / 8 < c.passStep / 8
  have := Nat.mod_lt ((c.gjob ev tb stream).row b) (show 0 < c.passStep by omega)
  omega

end

section
variable [Host] {c : Call} {Sc : Nat} {it : BitVec 64} {g : Nat → BitVec 64} {d : MachineData}

/-- **The record between two passes holds before the first pass**, for a state `σ` of the runtime there with the
entry's threads and live blocks. -/
theorem Call.MemAt.lateP (h : c.MemAt Sc it g d) (hp : Pre c) (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it)
    (hk : KeptOff c.σ.own c.m0.dmem d.dmem) {σ : RtState} (hat : RtAt c.rt σ d.dmem) (hth : SameThreads c.σ σ)
    (hlive : σ.live = c.σ.live) (hown : ∀ q, σ.own q → c.RtGone q)
    (hls : TlsScratch σ c.T c.sc.tbs c.sc.off c.sc.lines d.dmem) : c.LateP it σ c.sc.lines d.dmem := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  obtain ⟨σ1, -, -, -, -, hh⟩ := h.rt
  refine ⟨⟨hat, hls, hown, fun i hi q hq => .inr (.inr ⟨i, hi, hq⟩), hth, fun b hb _ => by rw [hlive]; exact hb,
    fun b hb hn => absurd (hlive ▸ hb) hn, fun q h1 h2 => hk q (fun ho => h1 (.inl ho)) h2,
    fun p hp0 hu => hh p hp0 hu, fun q hq => h.mem q fun hx => hq ?_,
    fun hT => Woken.of_kept fun q hq => h.pool_same hp hSc hsh ⟨hT, .inr (.inl hq)⟩,
    hPR.2.2.2.2.of_same (fun hT q hq => h.pool_same hp hSc hsh ⟨hT, .inr (.inl hq)⟩) fun q hq => h.id_same hp hSc hsh hq⟩,
    fun hT => (hPR.1.2.1 hT).words.keep fun q hq => h.pool_same hp hSc hsh ⟨hT, .inl hq⟩, fun b hb hx => ?_⟩
  · rcases hx with hx | hx | hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inr (.inl (.inl hx))))
    · exact .inr (.inr (.inl (hp.on_stack hSc (.inr hx))))
    · exact .inr (.inr (.inr (.inl (.inr (.inl hx)))))
  · rcases hx with hx | hx
    · exact absurd (hlive ▸ hb) hx
    · exact .inr hx

end

end

#guard_axioms Call.gjob_byte
#guard_axioms Call.MemAt.lateP

end ProverX64V3Clmul.Ntt.Transform
