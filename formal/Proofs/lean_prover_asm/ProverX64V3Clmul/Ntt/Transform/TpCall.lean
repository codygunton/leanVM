module

public import ProverX64V3Clmul.Ntt.Transform.Transpose
public import ProverX64V3Clmul.Ntt.Transform.TpWalks
import all ProverX64V3Clmul.Ntt.Transform.TpWalks
import ProverAsm.Heavy

/-!
# `transform`: the transpose's call of `__tls_get_addr`, run

`Call.tlsT_call`: from directive 290 (`Call.AtTlsT`), under `TlsGetAddrSpec` and `PltJmp`, the machine returns to 291
(`Call.AfterTlsT`). RAX is the thread's block of thread-local storage, RSP and the callee-saved registers are as before
the call, the direction flag is clear, and the plan's numbers and the closure's values hold of the ghosts (`Call.P291`).
Memory and the runtime are as after the call at 438 (`Call.FrTls`, `Call.RtTls`). No stop is on the way. It is
`Call.tls_site` at the site 290, with the premises of `Call.tls_call`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-! ## The facts after the call -/

/-- The closure's values for ghosts that agree on its own. -/
theorem Tlm.congr {g g' : Nat → BitVec 64} {n nl m len : Nat} {w p : BitVec 64} (h : Tlm g n nl m len w p)
    (hg : ∀ j ∈ [31, 62, 63, 64, 65, 66, 67, 68, 69, 78, 79], g' j = g j) : Tlm g' n nl m len w p where
  pad := (congrArg BitVec.toNat (hg 62 (by decide))).trans h.pad
  tile := (congrArg BitVec.toNat (hg 63 (by decide))).trans h.tile
  stream := (hg 64 (by decide)).trans h.stream
  rows := (congrArg BitVec.toNat (hg 65 (by decide))).trans h.rows
  out := (hg 66 (by decide)).trans h.out
  chunk := (congrArg BitVec.toNat (hg 67 (by decide))).trans h.chunk
  words := (congrArg BitVec.toNat (hg 68 (by decide))).trans h.words
  msg := (hg 69 (by decide)).trans h.msg
  msgLen := (congrArg BitVec.toNat (hg 78 (by decide))).trans h.msgLen
  row := (congrArg BitVec.toNat (hg 79 (by decide))).trans h.row
  tasks := (congrArg BitVec.toNat (hg 31 (by decide))).trans h.tasks

/-- **The plan's numbers** in the ghosts on the transpose's path, whose first gathered pass does not read the lanes:
`P196r` without the facts on the machine's data. -/
structure Call.PlanT (c : Call) (g : Nat → BitVec 64) : Prop where
  rows : (g 20).toNat = 2 ^ (c.a.N - c.a.start)
  logD : (g 21).toNat = c.a.N
  deep : (g 22).toNat = planDeep c.a.N c.a.numNtts c.a.start
  parLog : (g 23).toNat = planParLog c.T c.a.N
  l2 : (g 24).toNat = 2 ^ 17 / c.a.numNtts
  floor : (g 25).toNat = max (planParLog c.T c.a.N) (c.a.N - planDeep c.a.N c.a.numNtts c.a.start)
  deepStart : (g 26).toNat = planDeepStart c.T c.a.N c.a.numNtts c.a.start
  maxG : (g 27).toNat = planFit (2 ^ 17) c.a.numNtts
  winRows : (g 28).toNat = c.a.windowRows
  num : (g 29).toNat = c.a.numNtts
  winLen : (g 39).toNat = c.a.windowRows * c.a.numNtts
  noLanes : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start

/-- The plan's numbers for ghosts that agree below `40` but at `30`. -/
theorem Call.PlanT.congr {c : Call} {g g' : Nat → BitVec 64} (h : c.PlanT g)
    (hg : ∀ j < 40, j ≠ 30 → g' j = g j) : c.PlanT g' where
  rows := (congrArg BitVec.toNat (hg 20 (by decide) (by decide))).trans h.rows
  logD := (congrArg BitVec.toNat (hg 21 (by decide) (by decide))).trans h.logD
  deep := (congrArg BitVec.toNat (hg 22 (by decide) (by decide))).trans h.deep
  parLog := (congrArg BitVec.toNat (hg 23 (by decide) (by decide))).trans h.parLog
  l2 := (congrArg BitVec.toNat (hg 24 (by decide) (by decide))).trans h.l2
  floor := (congrArg BitVec.toNat (hg 25 (by decide) (by decide))).trans h.floor
  deepStart := (congrArg BitVec.toNat (hg 26 (by decide) (by decide))).trans h.deepStart
  maxG := (congrArg BitVec.toNat (hg 27 (by decide) (by decide))).trans h.maxG
  winRows := (congrArg BitVec.toNat (hg 28 (by decide) (by decide))).trans h.winRows
  num := (congrArg BitVec.toNat (hg 29 (by decide) (by decide))).trans h.num
  winLen := (congrArg BitVec.toNat (hg 39 (by decide) (by decide))).trans h.winLen
  noLanes := h.noLanes

section
variable [Kraken.Labels]

/-- **At directive 291**: the direction flag clear, the plan's numbers, the closure's values, RAX's ghost the thread's
block `tb`, memory and the runtime after the call. -/
structure Call.P291 (c : Call) (Sc : Nat) (tb : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  plan : c.PlanT g
  tlm : Tlm g c.a.numNtts c.a.nLanes (c.a.N - c.a.start) c.a.msg.length c.a.w c.a.msgPtr
  tb : g 30 = tb
  mem : c.FrTls Sc d
  rt : c.RtTls d

variable {c : Call} {g : Nat → BitVec 64} {d : MachineData}

/-- The plan's numbers from the facts at `c196r`. -/
theorem Call.PlanT.of (h : c.P196r g d) : c.PlanT g := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -, h20, h21, h29⟩, h22⟩, h23⟩, h24, h25, h26⟩, h27⟩, hr⟩, h28⟩, h39⟩ := h
  exact ⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h39, hr⟩

end

section
variable [Host] {k : Nat} {c : Call}

/-- **The machine at 291**, `s0` its state before the call: the cut `c291` with its facts, RAX the thread's block, RSP
and the callee-saved registers as in `s0`. -/
def Call.AfterTlsT (c : Call) (k Sc : Nat) (tb : BitVec 64) (s0 s : MachineState) : Prop :=
  (∃ g, At2 k c.m0 fsz c.Out (fun _ _ => False) c291 (c.P291 Sc tb) g s (rtRel c.σ.own)) ∧
    reg s.data .rax = tb ∧ rspOf s.data = rspOf s0.data ∧
    ∀ r, calleeSaved r = true → reg s.data r = reg s0.data r

/-- Memory after the call, the invocation's entry data and runtime state named by equations. -/
theorem Call.AfterTlsT.frame {Sc : Nat} {tb : BitVec 64} {s0 s : MachineState} (h : c.AfterTlsT k Sc tb s0 s)
    {σ : RtState} {m : MachineData} (hσ : c.σ = σ) (hm : c.m0 = m) :
    SameOutside m.dmem s.data.dmem fun p => InRange (rspOf m - BitVec.ofNat 64 624) 624 p ∨ σ.own p ∨
      InRange (rspOf m - BitVec.ofNat 64 624 - BitVec.ofNat 64 Sc) Sc p ∨ Unm m p := by
  subst hσ hm
  obtain ⟨⟨_, hA⟩, -⟩ := h
  exact hA.p.mem

/-! ## The registers across a call -/

/-- **A cut with more registers named**, each by a ghost that has its value, and with another return address. -/
theorem Call.named {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    {j : Nat} {ex : List (Reg64 × Sym)} (h1 : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g s)
    (hf : stFree none A.S = true)
    (hreg : ∀ r v, ({ A with ret := j, regs := A.regs ++ ex } : Cut2).S.reg r = some v →
      A.S.reg r = some v ∨ ∃ q, v = .var q ∧ s.data.regs.get64 r = g q) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) { A with ret := j, regs := A.regs ++ ex } P g s := by
  have hm := Match.ret (ra := (Host.addrOf (k + j)).toBitVec) h1.m hf
  refine ⟨h1.pc, h1.fixed, ⟨h1.wf.noWrap, h1.wf.mapped, h1.wf.disjointOf⟩,
    { hm with regs := fun r v h => ?_ }, h1.kept, h1.frame, h1.outer, h1.born, h1.p⟩
  rcases hreg r v h with h2 | ⟨q, rfl, e⟩
  · exact hm.regs r v h2
  · exact e

/-- **RAX, RSP and the callee-saved registers after a call** at a site whose cuts name them by ghosts, for ghosts that
differ only in RAX's. -/
theorem Call.kept_regs {A B : Cut2} (hAl : BaseLike A) (hBl : BaseLike B)
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {s0 s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g s0)
    (hB : At2 k c.m0 fsz c.Out (fun _ _ => False) B P' g' s (rtRel c.σ.own)) (hg : ∀ j, j ≠ 30 → g' j = g j)
    (a0 : A.S.reg .rsp = some (.ptr 0 8)) (b0 : B.S.reg .rsp = some (.ptr 0 8)) (bax : B.S.reg .rax = some (.var 30))
    (hv : ∀ r, calleeSaved r = true → ∃ q, q ≠ 30 ∧ A.S.reg r = some (.var q) ∧ B.S.reg r = some (.var q)) :
    reg s.data .rax = g' 30 ∧ rspOf s.data = rspOf s0.data ∧
      ∀ r, calleeSaved r = true → reg s.data r = reg s0.data r := by
  refine ⟨hB.m.regs .rax _ bax, ?_, fun r hr => ?_⟩
  · have ha : rspOf s0.data = (A.envAt k g s0.data).base 0 + BitVec.ofInt 64 8 := hA.m.regs .rsp _ a0
    have hb : rspOf s.data = (B.envAt k g' s.data).base 0 + BitVec.ofInt 64 8 := hB.m.regs .rsp _ b0
    have ea : (A.envAt k g s0.data).base 0 = g 17 :=
      Env.base_eq (regions_at (A := A) (r := 0) (j := 17) (n := fsz + 8) (by rw [hAl.rs]; rfl))
    have eb : (B.envAt k g' s.data).base 0 = g' 17 :=
      Env.base_eq (regions_at (A := B) (r := 0) (j := 17) (n := fsz + 8) (by rw [hBl.rs]; rfl))
    rw [hb, ha, ea, eb, hg 17 (by decide)]
  · obtain ⟨q, hq, h1, h2⟩ := hv r hr
    have ha : reg s0.data r = g q := hA.m.regs r _ h1
    have hb : reg s.data r = g' q := hB.m.regs r _ h2
    rw [hb, ha, hg q hq]

/-! ## The call -/

/-- **`c290` with RBX, R13 and R15 named**, its call returning to `291`. -/
theorem Call.at290r {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c290 c.P290 g s) :
    ∃ g1, At2 k c.m0 fsz c.Out (fun _ _ => False) c290r c.P290 g1 s := by
  obtain ⟨f44, f45, f46, fr⟩ := c290_free
  have upd : ∀ (g' : Nat → BitVec 64) (j : Nat) (x : BitVec 64),
      At2 k c.m0 fsz c.Out (fun _ _ => False) c290 c.P290 g' s → 44 ≤ j → j < 62 → stFree (some j) c290.S = true →
      At2 k c.m0 fsz c.Out (fun _ _ => False) c290 c.P290 (setG g' j x) s := fun g' j x h hj hj' hS => by
    refine h.update (by omega) (fun q hq => ?_) hS (fun _ => Iff.rfl)
      ⟨P196r_low (fun i hi => setG_ne (by omega)) h.p.plan, h.p.tlm.congr fun i hi => setG_ne ?_⟩
    · have hlt : ∀ q ∈ c290.rs, q.1 < 20 := by decide
      have := hlt q hq
      omega
    · have hi' : ∀ i ∈ [31, 62, 63, 64, 65, 66, 67, 68, 69, 78, 79], i < 44 ∨ 62 ≤ i := by decide
      have := hi' i hi
      omega
  have h1 := upd g 44 (s.data.regs.get64 .r13) hA (by decide) (by decide) f44
  have h2 := upd _ 45 (s.data.regs.get64 .r15) h1 (by decide) (by decide) f45
  have h3 := upd _ 46 (s.data.regs.get64 .rbx) h2 (by decide) (by decide) f46
  refine ⟨_, Call.named (A := c290) (j := 291) (ex := [(.rbx, .var 46), (.r13, .var 44), (.r15, .var 45)]) h3 fr
    fun r v h => ?_⟩
  change c290r.S.reg r = some v at h
  rw [c290r_reg] at h
  by_cases hbx : r = .rbx
  · subst hbx
    rw [ite_eq_left rfl] at h
    cases h
    refine .inr ⟨46, rfl, ?_⟩
    rw [setG_eq]
  by_cases h13 : r = .r13
  · subst h13
    rw [ite_eq_right hbx, ite_eq_left rfl] at h
    cases h
    refine .inr ⟨44, rfl, ?_⟩
    rw [setG_ne (by decide), setG_ne (by decide), setG_eq]
  by_cases h15 : r = .r15
  · subst h15
    rw [ite_eq_right hbx, ite_eq_right h13, ite_eq_left rfl] at h
    cases h
    refine .inr ⟨45, rfl, ?_⟩
    rw [setG_ne (by decide), setG_eq]
  · rw [ite_eq_right hbx, ite_eq_right h13, ite_eq_right h15] at h
    exact .inl h

/-- **The transpose's call of `__tls_get_addr`**, for any invocation `c` whose fields the equations name: from directive
290 to 291, under the callee's contract for `Sc` bytes of stack, `Sc + 624 ≤ Sr`. -/
theorem Call.tlsT_call (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    {g : Nat → BitVec 64} {s : MachineState} (hA : c.AtTlsT k g s) {rt : Runtime} {σ : RtState} {Sr Sc : Nat}
    {m : MachineData} {tb : BitVec 64} (hrt : c.rt = rt) (hσ : c.σ = σ) (hS : c.S = Sr) (hm0 : c.m0 = m)
    (hSc : Sc + 624 ≤ Sr) (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr")
    (harg : ∀ q, InRange (off (rspOf m) 8) 8 q → ¬ σ.own q ∧ ¬ scratchRet m Sr q)
    (hti : ∀ d : MachineData,
      SameOutside m.dmem d.dmem (fun p => InRange (rspOf m - BitVec.ofNat 64 624) 624 p) →
        TlsIndexAt d.dmem (addrOf inTaskTlsIndexLabel)) :
    Eventually (step1 Host.exe) (fun s2 => c.AfterTlsT k Sc tb s s2) s := by
  subst hrt hσ hS hm0
  obtain ⟨g1, hA0⟩ := Call.at290r hA.1
  have h196 := hA0.p.plan
  have hne : ∀ j ∈ [31, 62, 63, 64, 65, 66, 67, 68, 69, 78, 79], j ≠ 30 := by decide
  refine (Call.tls_site (P' := c.P291 Sc tb) hp hk site290 hA0 h196.1.1.1.1.1.1.1.1 h196.1.1.1.1.1.1.1.2.1 hSc htls
    hplt harg hti fun g' _ hg h30 hdf hfr hrt => ⟨hdf, (Call.PlanT.of h196).congr fun j _ hj => hg j hj,
      hA0.p.tlm.congr fun j hj => hg j (hne j hj), h30, hfr, hrt⟩).mono fun s2 ⟨g2, hg, hB⟩ => ?_
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c291_saved
  obtain ⟨hax, hsp, hsv⟩ := Call.kept_regs site290.likeA site290.likeB hA0 hB hg c291_regs.1 c291_regs.2.1
    c291_regs.2.2 fun r hr => by
      rcases calleeSaved_cases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨46, by decide, c1⟩
      · exact ⟨25, by decide, c2⟩
      · exact ⟨2, by decide, c3⟩
      · exact ⟨44, by decide, c4⟩
      · exact ⟨31, by decide, c5⟩
      · exact ⟨45, by decide, c6⟩
  exact ⟨⟨g2, hB⟩, hax.trans hB.p.tb, hsp, hsv⟩

end

end

#guard_axioms Call.at290r
#guard_axioms Call.kept_regs
#guard_axioms Call.tlsT_call

end ProverX64V3Clmul.Ntt.Transform
