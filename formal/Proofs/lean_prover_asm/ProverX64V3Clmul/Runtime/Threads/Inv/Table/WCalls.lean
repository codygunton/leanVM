import ProverX64V3Clmul.Runtime.Threads.Inv.Table.WKinds3

/-!
# `Classified.ev` at W's calls, keyed on the return address, and at the `ud2`

- `wCalls`, **`OCalls`: `O`'s callee × return-site table.** A call of the loop (173 `syscall` through RBX, the futex
  wait; 176 `__errno_location` through RBP; 204 `drain`) goes to its callee's entry with the return address its
  site's next place. There the classification reads `O`, and `OCalls` is what `O` must read at such an entry: the
  caller's phase and, at the callee's RSP (8 below the caller's), the caller's remembered generation (the frame word
  `[rsp+64]` of the park, R12 at `take`), a worker. It is per-site data: one row a call site.
- **`ev_call`**: `Classified.ev` at each call of `wCalls`, one lemma. The symbolic executor steps the call (RBX and RBP
  the labels `LoopOk` holds): the return address pushed below the frame, the place the callee's.
- **`ev_ud2`** (283): `ud2` has no step in Kraken's semantics (`invalid_opcode`), so no move starts there.

Named premises: `O` reads its table (`hO`); the callees lie outside the loop (`hcal`); the 8 bytes below the frame are
the thread's private bytes, mapped in the view, not wrapping (`hbelow`); the thread's private bytes are untracked
(`hpt`).
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
  ProverX64V3Clmul.Pool ProverX64V3Clmul.DispKit
open Gen (Ph)

/-- **A call of the loop**: its directive, its callee, the caller's phase, whether the caller remembers the
generation in the frame word `[rsp+64]` (the park) or in R12 (`take`). -/
structure WCall where
  J : Nat
  callee : String
  ph : Ph
  frame : Bool

/-- A place of the park's futex path. -/
def LK.isPark : LK → Bool
  | .park _ => true
  | _ => false

/-- `drain`'s label. -/
def drainL : String := "_RNvCsbEINLP2WzYj_8parallel5drain"

/-- **The loop's calls.** -/
def wCalls : List WCall :=
  [⟨173, "syscall", .idle, true⟩, ⟨176, "__errno_location", .idle, true⟩, ⟨204, drainL, .take, false⟩]

/-- The caller's remembered generation read at its callee's entry (RSP 8 below the caller's). -/
def WCall.rem (c : WCall) (l : MachineState) : Nat :=
  if c.frame then wordOf l.data.dmem (rspOf l.data + 72#64) 8 else (reg l.data .r12).toNat

/-- **`O`'s callee × return-site table**: at a callee's entry whose return address is the next place of one of the
loop's calls, `O` reads the caller's phase, its remembered generation, a worker. -/
def OCalls [Host] (O : Gen.Cls MachineState) (k : Nat) : Prop :=
  ∀ c ∈ wCalls, ∀ l : MachineState, l.pc = Kraken.label! c.callee → retOf l.data = Host.addrOf (k + c.J + 1) →
    O.ph l = some c.ph ∧ O.rem l = c.rem l ∧ O.wk l = true

/-- At a call: the 8 bytes below the frame (region 0), RBX and RBP `syscall`'s and `__errno_location`'s labels. -/
def cS0 : SState := init [8] [(.rsp, .ptr 0 8), (.rbx, .label "syscall"), (.rbp, .label "__errno_location")]

/-- The executor's state after the call at `J`. -/
def cS (J : Nat) : SState := ((opAt wCode J cS0).map (·.1)).getD (init [])

theorem wCalls_ok : ∀ c ∈ wCalls, opAt wCode c.J cS0 = some (cS c.J, .call c.callee) ∧ blkAt c.J = none ∧
    c.J < wCode.length ∧ (lk c.J).isF = true ∧ (c.frame = true → LK.isPark (lk c.J) = true) ∧
    (c.frame = false → lk c.J = .take) ∧ (c.frame = true → c.ph = .idle) ∧ (c.frame = false → c.ph = .take) ∧
    (cS c.J).reg .rsp = some (.ptr 0 0) ∧ (cS c.J).mem = [⟨0, 0, 8, .retAddr⟩] ∧
    keepAs [.r12, .r13, .r14, .r15, .rbx, .rbp] (cS c.J) cS0 = true := by decide +kernel

section
variable [Host] {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}
  {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- Off the loop `x64ClsB` is `O`. -/
theorem clsB_off {l : MachineState} (h : loopIdx k l.pc = none) :
    (x64ClsB L k m0 Rx O).ph l = O.ph l ∧ (x64ClsB L k m0 Rx O).rem l = O.rem l ∧
      (x64ClsB L k m0 Rx O).wk l = O.wk l := by
  simp only [x64ClsB, x64ClsT, x64Cls, h, and_self]

/-- **`Classified.ev` at a call of the loop** (`wCalls`: 173, 176, 204), on `x64ClsB`: the return address pushed
below the frame, the callee's entry, where `O` reads the caller's phase and remembered generation (`OCalls`). -/
theorem ev_call (hp : Placed wCode k) {P : Gen.Site} {c : WCall} (hc : c ∈ wCalls) (hO : OCalls O k)
    (hcal : ∀ c ∈ wCalls, loopIdx k (Kraken.label! c.callee) = none) {tb : BitVec 64} {gs gs' : G}
    {s l : MachineState} {m : DataMem} {es : List Ent} {p : Ph}
    (hpt : ∀ x, x64Pv L tb x → ¬ P.Trk x)
    (hpc : s.pc = Host.addrOf (k + c.J)) (hnl : ¬ lib s.pc) (hph : (x64ClsB L k m0 Rx O).ph s = some p)
    (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s)
    (hbelow : Mapped m (rspOf s.data - 8#64) 8 ∧ (rspOf s.data - 8#64).toNat + 8 ≤ 2 ^ 64 ∧
      ∀ q, InRange (rspOf s.data - 8#64) 8 q → x64Pv L tb q)
    (hmv : Moves (arch lib Call Spawn) tb gs (s, m) gs' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  obtain ⟨hq, hb, hJl, hF, hfr, htk, hpi, hpt', hsp', hmem, hkp⟩ := wCalls_ok c hc
  obtain ⟨-, hlo, -, -, hpo, hth, hrems, hwks⟩ := facts_atB hp hJl hb hF hpc hph hsm
  obtain ⟨hmap, hnw, hpv⟩ := hbelow
  -- the phase: the caller's
  have hpc4 : p = c.ph := by
    cases h : c.frame
    · rw [htk h] at hpo; rw [hpt' h]; simp only [phOf, Option.some.injEq] at hpo; exact hpo.symm
    · have hk := hfr h
      cases hn : lk c.J <;> rw [hn] at hk hpo <;> simp only [LK.isPark, reduceCtorEq] at hk
      rw [hpi h]; simp only [phOf, Option.some.injEq] at hpo; exact hpo.symm
  subst hpc4
  -- the step: the return address pushed below the frame, at the callee
  set a := rspOf s.data - 8#64
  let env : Env := Env.ofMachine { s.data with dmem := m } [(a, 8)] (ret := (Host.addrOf (k + c.J + 1)).toBitVec)
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env cS0 { s.data with dmem := m } :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨(by
        show rspOf s.data = a + BitVec.ofInt 64 8
        simp only [a, show BitVec.ofInt 64 8 = 8#64 by decide, BitVec.sub_add_cancel]),
      hlo.2.2.1, hlo.2.2.2.1, trivial⟩ trivial trivial trivial
  have hst := opStep hp hq hwf.toWFRo hm0 fun _ _ ↦ rfl
  have hv : view s m = ⟨{ s.data with dmem := m }, Host.addrOf (k + c.J)⟩ := by simp [view, hpc]
  have hw : wrIn (cS c.J) 8 = true := by unfold wrIn; rw [hmem]; rfl
  have hin : ∀ q, env.Wr q → InRange a 8 q := fun q ⟨r, b, n, hr, _, i, hi, hq⟩ ↦ by
    match r, hr with
    | 0, hr =>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hq]; exact inRange_add _ hi (by omega)
    | _ + 1, hr => simp [env, Env.ofMachine] at hr
  have hout : ∀ st : MachineState, Match env (cS c.J) st.data → ∀ q, ¬ InRange a 8 q →
      st.data.dmem.get? q = m.get? q := fun st hs q hq ↦
    hs.get?_mem0_ro hwf.toWFRo fun ⟨w, hw', b, sz, hr, h1, h2⟩ ↦ hq (by
      rw [hmem, List.mem_singleton] at hw'; subst hw'
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [InRange]; bv_omega)
  have h1 : stepS Host.exe (view s m) fun st _ ws ↦ (Match env (cS c.J) st.data ∧
      PcOk env (.call c.callee) (Host.addrOf (k + c.J + 1)) st) ∧ ∀ sp ∈ ws, ∀ q ∈ addrs sp, InRange a 8 q := by
    rw [hv]; exact stepS.mono (fun _ _ ws h ↦ ⟨h.1, fun sp hsp q hq ↦
      hin q (h.2 sp hsp q (mem_addrs hq).1 (mem_addrs hq).2)⟩) (stepS_of_step1Acc hst)
  obtain ⟨hs, hpcl, hret⟩ : Match env (cS c.J) l.data ∧ l.pc = Kraken.label! c.callee ∧
      retOf l.data = Host.addrOf (k + c.J + 1) := by
    obtain ⟨h1', h2'⟩ := hmv.2 (fun _ y ↦ Match env (cS c.J) y.1.data ∧
      PcOk env (.call c.callee) (Host.addrOf (k + c.J + 1)) y.1) (.inr ⟨hnl, stepS.mono (fun st _ _ h _ _ ↦ h.1) h1⟩)
    exact ⟨h1', h2'⟩
  have hes := quiet_moves (Trk := fun q ↦ ¬ InRange a 8 q) hnl (stepS.mono (fun st _ ws h ↦
    ⟨fun sp hsp q hq hn ↦ hn (h.2 sp hsp q hq), fun q hq ↦ hout st h.1.1 q hq⟩) h1) hmv
  have hoff : Gen.Off x64Rd P.Trk es := fun e he x ⟨y, hy, hyx⟩ ↦ hyx ▸ hpt _
    (hpv _ (Classical.byContradiction (hes e he y hy)))
  -- the callee's entry: `O`'s table
  obtain ⟨hph2, hrem2, hwk2⟩ := clsB_off (L := L) (m0 := m0) (Rx := Rx) (O := O)
    (show loopIdx k l.pc = none by rw [hpcl]; exact hcal c hc)
  obtain ⟨hOp, hOr, hOw⟩ := hO c hc l hpcl hret
  have hreg : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15, .rbx, .rbp], reg l.data r = reg s.data r := fun r hr ↦ by
    have hk := List.all_eq_true.1 hkp r hr
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hk
    obtain ⟨he, v', hv'⟩ := hk
    exact (hs.regs r v' (he.trans hv')).trans (hm0.regs r v' hv').symm
  have hspl : rspOf l.data = a := by
    have := hs.regs .rsp _ hsp'
    simp [Sym.eval, Env.base, env, Env.ofMachine] at this; exact this
  -- the remembered generation: the frame word `[rsp+64]` above the pushed word, or R12
  have hremc : c.rem l = loopRem (lk c.J) s := by
    unfold WCall.rem
    cases h : c.frame
    · rw [htk h]; simp only [Bool.false_eq_true, ↓reduceIte, loopRem, hreg .r12 (by simp)]
    · have hk := hfr h
      cases hn : lk c.J <;> rw [hn] at hk <;> simp only [LK.isPark, reduceCtorEq] at hk
      simp only [↓reduceIte, loopRem, frRem]
      have e : rspOf l.data + 72#64 = rspOf s.data + 64#64 := by rw [hspl]; simp only [a]; bv_omega
      rw [e]
      refine wordOf_congr fun j hj ↦ ?_
      have hq : ¬ InRange a 8 (rspOf s.data + 64#64 + BitVec.ofNat 64 j) := by
        have e2 : rspOf s.data + 64#64 + BitVec.ofNat 64 j - a = BitVec.ofNat 64 (72 + j) := by
          simp only [a]; rw [BitVec.ofNat_add]; bv_omega
        simp only [InRange, e2, BitVec.toNat_ofNat]; omega
      rw [hout l hs _ hq]
      exact hsm.2 _ (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frame_pv hth (by omega))
  exact ev_stay (phOf_cases hpo) (hph2.trans hOp) (by rw [hrem2, hOr, hremc, hrems])
    (by rw [hwk2, hOw, hwks]) hoff

end

/-! ## The `ud2` -/

theorem ud2_ok : wCode[283]? = some (.instr (.regular .W64 .W64 .ud2)) := by decide +kernel

section
variable [Host] {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}
  {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **`ud2` has no step**: Kraken executes it as `invalid_opcode`. -/
theorem stepS_ud2 (hp : Placed wCode k) (d : MachineData)
    {post : MachineState → List (Std.Rco Kraken.AddressBound) → List (Std.Rco Kraken.AddressBound) → Prop} :
    ¬ stepS Host.exe ⟨d, Host.addrOf (k + 283)⟩ post := by
  have hk := Cfg.placed_infix hp ud2_ok
  have hd := hk.cons.1
  have hz : 0 < Host.layout.size (k + 283) := by
    unfold Kraken.Layout.size
    rw [hd]
    exact Host.layout.instrSize_pos _
  unfold stepS Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog) (Host.directivesAtAddress_addrOf hd hz)]
  simp [Directives.interp, Directive.interp, Instr.interp, Kraken.X64.Operation.interp, AllS]

/-- **`Classified.ev` at the `ud2`** (283): no move starts there. -/
theorem ev_ud2 (hp : Placed wCode k) {P : Gen.Site} {tb : BitVec 64} {gs gs' : G} {s l : MachineState}
    {m : DataMem} {es : List Ent} {p : Ph} (hpc : s.pc = Host.addrOf (k + 283)) (hnl : ¬ lib s.pc)
    (hmv : Moves (arch lib Call Spawn) tb gs (s, m) gs' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  exfalso
  rcases hmv.1 with ⟨hl, -⟩ | ⟨-, hs⟩
  · exact hnl hl
  · have hv : view s m = ⟨{ s.data with dmem := m }, Host.addrOf (k + 283)⟩ := by simp [view, hpc]
    rw [hv] at hs
    exact stepS_ud2 hp _ hs

end

end ProverAsm.Threads.Inv
