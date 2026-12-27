module

public import ProverX64V3Clmul.Ntt.Transform.MdPlan
public import ProverX64V3Clmul.Ntt.Transform.MdCall
import ProverAsm.Contract.Commit.BlockLog
import ProverAsm.Heavy

/-!
# `transform`: the deep pass's job at its dispatch (1021), and the runs from 820

- `Call.deepEnv`: at a cut that knows `deepW`'s words, the environment of the deep pass's job (`ChunksEnvAt`), and its
  closure's captures (`DeepCapsAt` by `Call.DeepEnv.caps`) for the plan `Call.deepPlan`, the sink and the defer flag
  `1`.
- `Call.MidEnd`: where this part ends, at 1160 with every layer done, or at 1021 with the job's environment.
- `Call.s820_1021` and `Call.s820r_1021`: the runs from 820, after a transpose with no gathered pass (through
  `replicate`), and after the gathered passes.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.Replicate (FnSpec)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The plan that the deep pass takes. -/
def Call.deepPlan (c : Call) : ProverAsm.Model.Ntt.Plan :=
  ⟨c.a.N, c.a.numNtts, c.a.start, c.ds, planFit (2 ^ 17) c.a.numNtts⟩

/-- **The deep pass's job is in the frame**: the environment's word at `120(%rsp)`, its two words at `168(%rsp)`, the
word of the captures' address at `144(%rsp)`, the captures at `208(%rsp)`, the view at `32(%rsp)`. -/
structure Call.DeepEnv (c : Call) (d : DataMem) : Prop where
  env : ChunksEnvAt d (c.fr 128) (c.fr 176) (c.fr 152) (c.fr 216) (c.fr 40) c.a.w
    (c.a.numNtts * 2 ^ c.a.blockLog c.T) (c.a.windowRows * c.a.numNtts)
  words : WordsAt d (c.fr 216) [(0, (c.fr 208).toNat), (8, (c.fr 328).toNat), (16, (c.fr 568).toNat),
    (24, (reg c.m0 .rsi).toNat), (32, (c.fr 544).toNat), (40, (c.fr 552).toNat), (48, (c.fr 560).toNat),
    (56, (c.fr 192).toNat), (64, (c.fr 296).toNat), (72, (c.fr 200).toNat)]
  first : UsizeAt d (c.fr 208) (c.a.firstRow / 2 ^ c.a.blockLog c.T)
  plan : WordsAt d (c.fr 328) [(0, c.a.N), (8, c.a.numNtts), (16, c.a.start), (24, c.ds),
    (32, planFit (2 ^ 17) c.a.numNtts), (40, c.a.blockLog c.T), (48, c.a.numNtts * 2 ^ c.a.blockLog c.T),
    (56, c.a.N - c.a.blockLog c.T), (64, c.a.sink.data.toNat)]
  defer : BytesAt d (off (c.fr 328) 80) [1]
  chunk : UsizeAt d (c.fr 568) (c.a.numNtts * 2 ^ c.a.blockLog c.T)
  logD : UsizeAt d (c.fr 544) c.a.N
  num : UsizeAt d (c.fr 552) c.a.numNtts
  deepStart : UsizeAt d (c.fr 560) c.ds
  outer : UsizeAt d (c.fr 192) (c.a.N - c.a.blockLog c.T)
  data : UsizeAt d (c.fr 296) c.a.sink.data.toNat
  logTask : UsizeAt d (c.fr 200) (c.a.blockLog c.T)
  planVt : UsizeAt d (off (c.fr 328) 72) c.a.sink.vtable.toNat
  dataVt : UsizeAt d (off (c.fr 296) 8) c.a.sink.vtable.toNat

omit [Kraken.Labels] in
/-- The captures, as the closure's contract states them. -/
theorem Call.DeepEnv.caps {c : Call} {d : DataMem} (h : c.DeepEnv d) :
    DeepCapsAt d (c.fr 216) (reg c.m0 .rsi) c.deepPlan (c.a.blockLog c.T) c.a.firstRow (some c.a.sink) true :=
  ⟨_, _, _, _, _, _, _, _, _, h.words, h.first, h.plan, h.defer, h.chunk, h.logD, h.num, h.deepStart, h.outer,
    h.data, h.logTask, fun _ hx => Option.some.inj hx ▸ ⟨h.planVt, h.dataVt⟩⟩

/-- **The deep pass's dispatch, or none**: at 1160 with every layer done, or at 1021 with the job in the frame. -/
def Call.MidEnd [Host] (c : Call) (k : Nat) (it : BitVec 64) (s : MachineState) : Prop :=
  c.AtM k it c1160m c.NoDeep s ∨ (c.AtM k it c1021 c.Deep s ∧ c.DeepEnv s.data.dmem)

end

end

public section

section
variable [Host] {k : Nat} {c : Call} {Sr : Nat} {it : BitVec 64}

/-- **The bytes of the frame that a cut knows.** -/
theorem frame_known {B : Cut2} (hBr : B.rs = gaRs) {P : (Nat → BitVec 64) → MachineData → Prop}
    {rel : Option (BitVec 64 → Prop)} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B P g s rel) {o n : Nat} {v : Sym}
    (hw : (⟨0, o, n, v⟩ : Write) ∈ B.words) :
    ∀ i < n, s.data.dmem.get? (c.fr (o + i)) = some (Sym.byteOf (v.eval (B.envAt k g s.data)) i) := by
  intro i hi
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have b0 : (B.envAt k g s.data).base 0 = g 17 := Env.base_eq (regions_at (j := 17) (n := fsz + 8) (by rw [hBr]; rfl))
  have h : s.data.dmem.get? ((B.envAt k g s.data).base 0 + BitVec.ofNat 64 (o + i)) =
      some (Sym.byteOf (v.eval (B.envAt k g s.data)) i) := hA.m.known ⟨0, o, n, v⟩ hw i hi
  rw [b0, h17] at h
  exact h

/-- **The deep pass's job is in the frame** at a cut that knows its words. -/
theorem Call.deepEnv {B : Cut2} (hBr : B.rs = gaRs) (hBw : ∀ w ∈ deepW, w ∈ B.words)
    {P : (Nat → BitVec 64) → MachineData → Prop} {rel : Option (BitVec 64 → Prop)} {g : Nat → BitVec 64}
    {s : MachineState} (hp : Pre c) (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B P g s rel)
    (hT : c.MidAt it g s.data) (hD : c.Deep g) : c.DeepEnv s.data.dmem := by
  obtain ⟨_, _, -, -, -, hrcx, -⟩ := hp.args
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have b0 : (B.envAt k g s.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz :=
    (Env.base_eq (regions_at (j := 17) (n := fsz + 8) (by rw [hBr]; rfl))).trans h17
  have b2 : (B.envAt k g s.data).base 2 = reg c.m0 .rsi :=
    (Env.base_eq (regions_at (j := Reg64.rsi.idx) (n := 48) (by rw [hBr]; rfl))).trans (hA.fixed.regs .rsi)
  have W : ∀ {o : Nat} {v : Sym}, (⟨0, o, 8, v⟩ : Write) ∈ deepW →
      UsizeAt s.data.dmem (c.fr o) (v.eval (B.envAt k g s.data)).toNat := fun {o v} hw =>
    ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi => by
      have h := frame_known hBr hA (hBw _ hw) i hi
      rwa [← c.fr_off o i] at h
  -- a word that holds an address of the frame, and one that holds a ghost's number
  have pt : ∀ {o t : Nat}, (⟨0, o, 8, .ptr 0 (Int.ofNat t)⟩ : Write) ∈ deepW →
      UsizeAt s.data.dmem (c.fr o) (c.fr t).toNat := fun {o t} hw => by
    have h := W hw
    have e : (Sym.ptr 0 (Int.ofNat t)).eval (B.envAt k g s.data) = c.fr t := by
      show (B.envAt k g s.data).base 0 + BitVec.ofInt 64 (Int.ofNat t) = _
      rw [b0, show BitVec.ofInt 64 (Int.ofNat t) = BitVec.ofNat 64 t by simp]
      rfl
    rwa [e] at h
  have num : ∀ {o j n : Nat}, (⟨0, o, 8, .var j⟩ : Write) ∈ deepW → (g j).toNat = n →
      UsizeAt s.data.dmem (c.fr o) n := fun hw hn => hn ▸ W hw
  have h2 : (g 2).toNat = c.a.start := (congrArg BitVec.toNat (hA.fixed.regs .rcx)).trans hrcx
  have hdat : (g 83).toNat = c.a.sink.data.toNat := congrArg BitVec.toNat hD.data
  have hvt : (g 87).toNat = c.a.sink.vtable.toNat := congrArg BitVec.toNat hD.vtable
  have ntt : UsizeAt s.data.dmem (c.fr 240) (reg c.m0 .rsi).toNat := by
    have h := W (o := 240) (v := .ptr 2 0) (by decide +kernel)
    have e : (Sym.ptr 2 0).eval (B.envAt k g s.data) = reg c.m0 .rsi := by
      show (B.envAt k g s.data).base 2 + BitVec.ofInt 64 0 = _
      rw [b2]
      exact BitVec.add_zero _
    rwa [e] at h
  have flag : BytesAt s.data.dmem (off (c.fr 328) 80) [1] := by
    intro i hi
    have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    have h := frame_known hBr hA (hBw ⟨0, 408, 1, .var 95⟩ (by decide +kernel)) 0 (by decide)
    rw [c.fr_off]
    show s.data.dmem.get? (c.fr 408 + BitVec.ofNat 64 0) = some 1
    rw [show c.fr 408 + BitVec.ofNat 64 0 = c.fr (408 + 0) from c.fr_off 408 0, h]
    refine congrArg some ?_
    exact byte_flag (b := true) hD.flag
  refine ⟨⟨pt (by decide +kernel), pt (by decide +kernel), ?_, pt (by decide +kernel),
    num (by decide +kernel) (congrArg BitVec.toNat hD.window), ?_, ?_⟩,
    ?_, num (by decide +kernel) hD.first, ?_, flag, num (by decide +kernel) hD.chunk, num (by decide +kernel) hT.logD,
    num (by decide +kernel) hT.num, num (by decide +kernel) hT.deepStart, num (by decide +kernel) hD.outer,
    num (by decide +kernel) hdat, num (by decide +kernel) hD.logTask, ?_, ?_⟩
  · rw [c.fr_off]
    exact pt (by decide +kernel)
  · rw [c.fr_off]
    exact num (by decide +kernel) hD.chunk
  · rw [c.fr_off]
    exact num (by decide +kernel) hD.len
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [c.fr_off]
    · exact pt (o := 216) (by decide +kernel)
    · exact pt (o := 224) (by decide +kernel)
    · exact pt (o := 232) (by decide +kernel)
    · exact ntt
    · exact pt (o := 248) (by decide +kernel)
    · exact pt (o := 256) (by decide +kernel)
    · exact pt (o := 264) (by decide +kernel)
    · exact pt (o := 272) (by decide +kernel)
    · exact pt (o := 280) (by decide +kernel)
    · exact pt (o := 288) (by decide +kernel)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [c.fr_off]
    · exact num (o := 328) (by decide +kernel) hT.logD
    · exact num (o := 336) (by decide +kernel) hT.num
    · exact num (o := 344) (by decide +kernel) h2
    · exact num (o := 352) (by decide +kernel) hT.deepStart
    · exact num (o := 360) (by decide +kernel) hT.maxG
    · exact num (o := 368) (by decide +kernel) hD.logTask
    · exact num (o := 376) (by decide +kernel) hD.chunk
    · exact num (o := 384) (by decide +kernel) hD.outer
    · exact num (o := 392) (by decide +kernel) hdat
  · rw [c.fr_off]
    exact num (by decide +kernel) hvt
  · rw [c.fr_off]
    exact num (by decide +kernel) hvt

/-- **From 842 to the end of this part.** No stop is on the way. -/
theorem Call.s842_1021 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hsh : c.OffShared it)
    (hin : c.InlShared it) (hs : c.PubShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) {s : MachineState}
    (h : c.AtM k it c842 (fun _ => True) s) : Eventually (step1 Host.exe) (c.MidEnd k it) s := by
  refine (Call.s842 hp hk hit harg hsh hin hs hc hcp h).bind fun s1 h1 => ?_
  rcases h1 with h1 | h1
  · exact .done _ (.inl h1)
  · refine (Call.s892 hp hk hit hin hs hc hcp h1).mono fun s2 h2 => .inr ⟨h2, ?_⟩
    obtain ⟨g, σ, ls, hA, -, -⟩ := h2
    exact Call.deepEnv rfl (by decide +kernel) hp hA hA.p.1 hA.p.2

/-- **From 820 after the gathered passes** to the deep pass's dispatch, or to 1160. No stop is on the way. -/
theorem Call.s820r_1021 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hsh : c.OffShared it)
    (hin : c.InlShared it) (hs : c.PubShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) {s : MachineState}
    (h : c.AtM k it c820r (fun _ => True) s) : Eventually (step1 Host.exe) (c.MidEnd k it) s :=
  (Call.s820r hp hk hit hin hs hc hcp h).bind fun _ h1 => Call.s842_1021 hp hk hit harg hsh hin hs hc hcp h1

/-- **From 820 after a transpose with no gathered pass**, through `replicate`, to the deep pass's dispatch, or to 1160.
The run may stop inside `replicate`. -/
theorem Call.s820_1021 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hsh : c.OffShared it)
    (hin : c.InlShared it) (hs : c.PubShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) (hv : c.MidRo it)
    (hS : Sr + 624 ≤ c.S) (hF : FnSpec c.rt Sr c.cell (c.sc.tbs 0) c.sc.off)
    (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel)
    (hds : planDeepStart c.T c.a.N c.a.numNtts c.a.start ≤ c.a.start) {s : MachineState} (h : c.At820n k it s) :
    Eventually (step1 Host.exe) (fun s' => c.MidEnd k it s' ∨ AtStop s') s := by
  refine (Call.s820t hp hk hit harg hsh hs hin hc hcp hv hS hF he hds h).bind fun s1 h1 => ?_
  rcases h1 with h1 | h1
  · exact ((Call.s841 hp hk hit hin hs hc hcp h1).bind fun _ h2 =>
      Call.s842_1021 hp hk hit harg hsh hin hs hc hcp h2).mono fun _ h => .inl h
  · exact .done _ (.inr h1)

/-- **`hand_over`'s start** (1160) from this part's end with no deep pass, as facts on registers and memory: the
window's rows are the codeword's. -/
theorem Call.AtM.at1160 (hp : Pre c) {s : MachineState} (h : c.AtM k it c1160m c.NoDeep s) :
    ∃ g σ ls, At2 k c.m0 fsz c.Out (fun _ _ => False) c1160m (fun g d => c.MidAt it g d ∧ c.NoDeep g) g s
        (rtRel c.RtGone) ∧ c.LateRt (c.LateS it) σ ls s.data.dmem ∧ (2 ≤ c.T → PoolWords c.pool c.wp c.T s.data.dmem) ∧
      NewLiveIn c.σ σ c.T c.sc.lines ls [] ∧ ∀ r < c.a.windowRows, ∀ l < c.a.numNtts,
        BytesAt s.data.dmem (off c.a.w (8 * (r * c.a.numNtts + l)))
          (codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + r) l).toBytes := by
  obtain ⟨g, σ, ls, hA, hL, hR⟩ := h
  exact ⟨g, σ, ls, hA, hL.core, hL.words, hL.new, hR.codeword hp hA.p.2.full⟩

end

end

#guard_axioms Call.deepEnv
#guard_axioms Call.s820r_1021
#guard_axioms Call.s820_1021
#guard_axioms Call.AtM.at1160

end ProverX64V3Clmul.Ntt.Transform
