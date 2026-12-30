module

public import ProverX64V3Clmul.Execute.WalkMem.E2.PutErr

/-!
# `walk::<Mem>`'s inlined `Machine::put` (x86-64): `Mem::conflict` and `Mem::spread`

- `put_conf`: from `Mem::conflict`'s block (`iC`), the cell written with another word, the error
  exit (`PutPost`'s error branch) or a stop.
- `put_after`: from the store's cut (`iA`), the cell stored, `Mem::spread` if it was linked, then
  the continuation (`iN`, `iN2`) or the error exit; or a stop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE errBytes NewErrAt u32Arg)
open ProverX64V3Clmul.Execute.SegRun (ErrAt)
open ProverAsm.Model.Execute (maxCells Cell Fault)
open LeanVM.Parameters (E)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ## The checks, as propositions -/

theorem PutCode.wf_spec {P : PutCode} (h : P.wf = true) :
    (P.mrPre = true ↔ P.mr ∈ P.rs ++ P.rl) ∧ laneSymOk P P.r = true ∧ rrSymOk P P.rr = true ∧
      (∀ o ∈ P.al, o % 16 = 8 ∧ o ≤ frameBytes) ∧ P.eo + 104 ≤ P.q ∧ P.q + 32 ≤ frameBytes ∧
      laneSymOk P P.e0 = true ∧ laneSymOk P P.e8 = true ∧ laneSymOk P P.e16 = true ∧
      ((∀ x ∈ P.rs ++ P.rl, calleeSaved x = true ∨ P.svKey x = true) ∧
        (∀ t ∈ P.sv, calleeSaved t.2.1 = true ∧ calleeSaved t.2.2 = true) ∧
        P.svKey P.mr = false) ∧ P.lk ∉ P.rs ++ P.rl ∧
      (∀ p ∈ P.rk, calleeSaved p.1 = true ∧ rkSymOk P p.2 = true) ∧ P.resOk = true := by
  simp only [PutCode.wf, PutCode.rkOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, ⟨h10a, h10b⟩, h10c⟩, h11⟩, h12⟩,
    h13⟩ := h
  have hm : P.mrPre = true ↔ P.mr ∈ P.rs ++ P.rl := by
    rw [← memR_iff]
    revert h1
    cases P.mrPre <;> simp
  refine ⟨hm, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h10a, h10b, h10c⟩, fun hl ↦ ?_, h12, h13⟩
  rw [memR_iff.mpr hl] at h11
  cases h11

/-- **The calls' result slot** (`resOk`): `144` unless the tails are direct, its bytes in the frame,
spills for any `hl`. -/
theorem PutCode.resOk_spec {P : PutCode} (h : P.resOk = true) :
    (P.direct = true ∨ P.eo = 144) ∧ P.eo + 112 ≤ frameBytes ∧
      ∀ hl, frameFree hl [] [(0, P.eo + 8, P.eo + 112)] = true := by
  simp only [PutCode.resOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, fun hl ↦ by cases hl <;> assumption⟩

theorem errCallOk_spec {P : PutCode} {hl : Bool} {o : Nat} {S : SState} (h : errCallOk P hl o S = true) :
    writesWithin S [(0, 0, 8)] = true ∧ frameFree hl [] [(0, 0, 8)] = true ∧
      S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 0 ((P.eo + 8 : Nat) : Int)) ∧
      (S.reg .rsi = some (.ptr 2 0) ∨ (P.mrKept = true ∧ S.reg .rsi = some (.reg P.mr))) ∧
      (S.reg .rdx = some (.un .trunc .W32 P.rr) ∨ S.reg .rdx = some P.rr) ∧
      S.reg .rcx = some (.ptr 0 ((o + 8 : Nat) : Int)) ∧ keepsRegs P.rs S = true ∧
      P.eo + 104 ≤ o ∧ o + 32 ≤ frameBytes ∧ savedOk P (·.2.1) S = true := by
  simp only [errCallOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-! ## The values -/

section
variable [Kraken.Labels] {env : Env}

/-- A `u32` argument the code truncates from a value `a < 2^32`. -/
theorem u32_trunc {m : MachineData} {e : Sym} {a : Nat} (ha : a < 2 ^ 32)
    (h : reg m .rdx = (Sym.un .trunc .W32 e).eval env)
    (hr : e.eval env = BitVec.ofNat 64 a) : u32Arg m .rdx = a := by
  unfold u32Arg
  rw [h]
  simp [Sym.eval, UnOp.apply, low, ext, Width.bits, hr]
  omega

omit [Kraken.Labels] in
/-- A `u32` argument the code passes as a value `a < 2^32`. -/
theorem u32_val {m : MachineData} {a : Nat} (ha : a < 2 ^ 32) (h : reg m .rdx = BitVec.ofNat 64 a) :
    u32Arg m .rdx = a := by
  unfold u32Arg
  rw [h, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans ha (by decide)),
    Nat.mod_eq_of_lt ha]

/-- Slot `eo`'s first word against `-1`: the call's `Ok`. -/
theorem okAt_eval {eo w : Nat} (h : env.load 0 (eo + 8) 8 = BitVec.ofNat 64 w) (hw : w < 2 ^ 64) :
    (okAt eo).eval env = decide (w = 2 ^ 64 - 1) := by
  show CmpOp.apply .eq .W64 (env.load 0 (eo + 8) 8) (BitVec.ofNat 64 18446744073709551615) = _
  rw [h]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro hq
    have := congrArg BitVec.toNat hq
    rwa [E1.toNat_ofNat_lt hw, E1.toNat_ofNat_lt (by decide)] at this
  · intro hq; rw [hq]; rfl

end

variable [Host] {k : Nat} {c : Ctx} {L : Nat} {hl : Bool}

/-- Slot `eo`'s first word, the environment's region `0`'s `eo + 8`. -/
theorem loadRes {m : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64} {eo w : Nat}
    (hw : WordAt m.dmem (c.slot eo) 8 w) :
    (c.env m ex ro ret).load 0 (eo + 8) 8 = BitVec.ofNat 64 w :=
  load_of_wordAt (o := eo + 8) (E1.env_base0) (by rw [slot_eq c eo]; exact hw)

/-- **An error at slot `eo` is not `Ok`**: its capacity, below `2^63`, is not `-1`. -/
theorem okAt_of_err {m : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {eo : Nat} {f : Nat → Option UInt8} {pc : Nat} {eb : List Region}
    (hnew : NewErrAt m.dmem (c.slot eo) f pc eb) : (okAt eo).eval (c.env m ex ro ret) = false := by
  obtain ⟨cap, -, hcap, hlt, -⟩ := hnew
  rw [okAt_eval (loadRes hcap) (by omega)]
  exact decide_eq_false (by omega)

/-- **`Ok` at slot `eo`**. -/
theorem okAt_of_ok {m : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {eo : Nat} (hw : WordAt m.dmem (c.slot eo) 8 (2 ^ 64 - 1)) :
    (okAt eo).eval (c.env m ex ro ret) = true := by
  rw [okAt_eval (loadRes hw) (by decide)]
  exact decide_eq_true rfl

/-- **The calls' result at slot `eo` as a callee's output**: frame bytes, none `Held` reads, no
fixed local. -/
theorem slotRes_ok {s : LS} {m : MachineData} (h : On c s L m) {eo : Nat}
    (heo : eo + 112 ≤ frameBytes) (hff : frameFree true [] [(0, eo + 8, eo + 112)] = true) :
    ∀ p, InRange (c.slot eo) errBytes p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := by
  intro p hp
  have hnw := h.frame_noWrap
  have hb0 : (c.env m [] [] 0).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hE : errBytes = 104 := rfl
  have hl := limW_of_slot (env := c.env m [] [] 0) hb0 hnw (o := eo) (n := errBytes) (by omega)
    (by decide) hp
  have hok := (h.spills_ok (ex := []) (ret := 0) (lim := [(0, eo + 8, eo + 112)]) (hl := true) hff
    p hl).1
  have hf : InRange (c.R - 8#64) frameBytes p := by
    obtain ⟨h1, h2⟩ := slot_range hnw (o := eo) (n := errBytes) (by omega) (by decide) hp
    have hnw' := hnw
    unfold NoWrap at hnw'
    rw [inRange_iff hnw']
    have : frameBytes = 2696 := rfl
    have : errBytes = 104 := rfl
    omega
  exact ⟨hf, hok.2⟩

/-- A slot's word kept by a call leaf that wrote only the return address. -/
theorem wordE_leaf {m st : MachineData} (hnw : NoWrap (c.R - 8#64) frameBytes) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64}
    (hs : SameOutside m.dmem st.dmem (E3.LeafW c m ex ro ret [(0, 0, 8)])) {q : Nat}
    (hq : q + 32 ≤ frameBytes) {v : E} (hv : WordE m.dmem (c.slot q) v) : WordE st.dmem (c.slot q) v := by
  have e : ∀ j, c.slot q + BitVec.ofNat 64 j = c.slot (q + j) := fun j ↦ by
    rw [c.slot_add, ← slot_eq c (q + j)]; congr 2; omega
  have kp : ∀ {o w : Nat}, o + 16 ≤ frameBytes → WordAt m.dmem (c.slot o) 8 w →
      WordAt st.dmem (c.slot o) 8 w := fun hle hw ↦
    wordAt_keep hw fun p hp ↦ hs p (E3.not_leafW_ret hnw (E3.slot_above hnw (n := 8) (by omega)
      (by decide) hp))
  obtain ⟨h0, h8, h16⟩ := hv
  refine ⟨kp (by omega) h0, ?_, ?_⟩
  · rw [e] at h8 ⊢; exact kp (by omega) h8
  · rw [e] at h16 ⊢; exact kp (by omega) h16

/-- **The locals kept by a call** that wrote only the result at slot `eo` and the frame above `R`
otherwise kept. -/
theorem keeps_call {s : LS} {m st1 st2 : MachineData} (h : On c s L m) {eo : Nat}
    (heo : eo + 112 ≤ frameBytes) (hff : frameFree hl [] [(0, eo + 8, eo + 112)] = true)
    {Wc : BitVec 64 → Prop} (hWc : ∀ p, Wc p → InRange (c.slot eo) errBytes p)
    (hfr : ∀ p, InRange c.R walkFrame p → ¬ Wc p → st2.dmem.get? p = st1.dmem.get? p) :
    KeepsLocals c hl st1 st2 := by
  have hnw := h.frame_noWrap
  have hb0 : (c.env m [] [] 0).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hE : errBytes = 104 := rfl
  intro p hp
  refine hfr p (E3.local_above hnw hp) fun hw ↦ ?_
  exact (h.spills_ok (ex := []) (ret := 0) (lim := [(0, eo + 8, eo + 112)]) (hl := hl) hff p
    (limW_of_slot hb0 hnw (o := eo) (n := errBytes) (by omega) (by decide) (hWc p hw))).2 hp

/-- **A frame load off the result at slot `eo`** (region `0`'s `o`, `8 ≤ o`) has the same value in
any environment at `m` as at `m1`, the frame above `R` but that result kept. -/
theorem frameLoad_eval {eo : Nat} (heo : eo + 112 ≤ frameBytes) {m1 m : MachineData}
    (hfr : FrameKeptAt c eo m1 m) (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat} (h8 : 8 ≤ o)
    (hs : o + n ≤ eo + 8 ∨ eo + 112 ≤ o) (hF : o + n ≤ frameBytes) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} :
    (c.env m ex ro ret).load 0 o n = (c.env m1 [] [] 0).load 0 o n := by
  unfold Env.load
  rw [E1.env_base0, E1.env_base0]
  congr 2
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  obtain ⟨hp, hn⟩ := frame_offAt hnw heo (o := o + i) (by omega) (by omega) (by omega)
  exact congrArg (·.getD 0) (hfr _ hp hn)

/-- **The calls' cell** (`rrSymOk`) has the same value in any walk's environment at `m` as at the
put's start `m1` (`PutSt`). -/
theorem rrSym_eval {P : PutCode} (heo : P.eo + 112 ≤ frameBytes) {e : Sym}
    (hok : rrSymOk P e = true) {s0 s : LS} {m0 m1 m : MachineData}
    (h : PutSt c hl s0 L m0 P.rs m1 s m P.eo) {ex : List Region} {ro : List Nat} {ret : BitVec 64} :
    e.eval (c.env m ex ro ret) = e.eval (c.env m1 [] [] 0) := by
  unfold rrSymOk at hok
  split at hok
  · rename_i x
    exact h.regs x (memR_iff.mp hok)
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨-, h0⟩, h1⟩, h2⟩ := hok
    exact frameLoad_eval heo h.frame h.on.frame_noWrap h0 h1 h2
  · cases hok

/-- **A call leaf's arguments** (`errCallOk`), from the put's state, the `Mem` in `mr` at the
walk's start `m`: `out` the result slot `eo(%rsp)`, the `Mem`, the cell `a`, the word's slot; the
registers `rs` kept. -/
theorem call_args {P : PutCode} (heo : P.eo + 112 ≤ frameBytes) {s0 s : LS} {m0 m1 m : MachineData}
    (h : PutSt c hl s0 L m0 P.rs m1 s m P.eo) {ret : BitVec 64} {S : SState} {st1 : MachineData}
    {o : Nat} (hm1 : Match (c.env m [] [] ret) S st1) (hc : errCallOk P hl o S = true) {a : Nat}
    (ha : a < 2 ^ 32) (hrr : P.rr.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 a)
    (hmr : P.mrKept = true → reg m P.mr = c.ma) (hrrOk : rrSymOk P P.rr = true) :
    reg st1 .rdi = c.slot P.eo ∧ reg st1 .rsi = c.ma ∧ u32Arg st1 .rdx = a ∧
      reg st1 .rcx = c.slot o ∧ ∀ x ∈ P.rs, reg st1 x = reg m x := by
  obtain ⟨-, -, -, hdi, hsi, hdx, hcx, hk, -⟩ := errCallOk_spec hc
  have hb0 : (c.env m [] [] ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb2 : (c.env m [] [] ret).regions[2]? = some (c.ma, memBytes) := rfl
  have hkeep : ∀ x ∈ P.rs, reg st1 x = reg m x := fun x hx ↦ keeps_reg hm1 hk hx
  have hrrE : P.rr.eval (c.env m [] [] ret) = BitVec.ofNat 64 a :=
    (rrSym_eval heo hrrOk h).trans hrr
  have hdx' : u32Arg st1 .rdx = a := by
    rcases hdx with hdx | hdx
    · exact u32_trunc ha (hm1.regs .rdx _ hdx) hrrE
    · exact u32_val ha ((hm1.regs .rdx _ hdx).trans hrrE)
  refine ⟨(hm1.regs .rdi _ hdi).trans ((eval_ptr hb0 (P.eo + 8)).trans (slot_eq c P.eo)), ?_, hdx',
    (hm1.regs .rcx _ hcx).trans ((eval_ptr hb0 (o + 8)).trans (slot_eq c o)), hkeep⟩
  rcases hsi with hsi | hsi
  · exact (hm1.regs .rsi _ hsi).trans ((eval_ptr hb2 0).trans (BitVec.add_zero _))
  · exact (hm1.regs .rsi _ hsi.2).trans (hmr hsi.1)

omit [Host] in
/-- A leaf of `confRetOk`'s stops at a directive. -/
theorem confRetOk_at {P : PutCode} {lf : Leaf} (h : confRetOk P hl lf = true) :
    lf.stop = .at P.iCok ∨ lf.stop = .at P.iSt := by
  simp only [confRetOk, isStop, hasC, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact .inl h
  · exact .inr h

omit [Host] in
/-- The fresh blocks of a call on the `Mem`, none of the new state's. -/
theorem fresh_blocks {s : LS} {σ' : RtState} {x' : ProverAsm.Model.Execute.Mem GPow} {hm' : MemHdrs}
    {tb' : Option Hints.GPowHdr} {eb : List Region} (h1 : ∀ b ∈ eb, b ∉ hm'.blocks x')
    (h2 : ∀ b ∈ eb, b ∉ s.otherBlocks) :
    ∀ b ∈ eb, b ∉ ({ s with σ := σ', mem := x', hm := hm', tb := tb' } : LS).blocks := by
  intro b hb hbs
  rw [LS.blocks_eq] at hbs
  rcases List.mem_append.mp hbs with h | h
  · exact h1 b hb h
  · exact h2 b hb h

/-- **`Mem::conflict`** (from `iC`, the `Mem` in `mr`): the cell `a` below `used` written with
another word, the put failing: the error exit, or a stop. -/
theorem put_conf (hpl : Placed ExecuteMem.code k) (hC : MemConflictSpec c.rt c.S)
    {P : PutCode} (hW : PutCore P hl) (hT : PutTail P)
    {s0 s : LS} {m0 m1 m : MachineData} (h : PutSt c hl s0 L m0 P.rs m1 s m P.eo) {a : Nat}
    {v : E} (ha : a < maxCells) (hlt : a < s.mem.used)
    (hrr : P.rr.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 a)
    (hmr : P.mrKept = true → reg m P.mr = c.ma) (hv : WordE m1.dmem (c.slot P.q) v) {fl : Fault}
    (hput : s.mem.put a v = .error fl) :
    Eventually (step1 Host.exe) (PutPostF c k hl s0 L m0 P P.eo P.tE m1 s a v)
      ⟨m, Host.addrOf (k + P.iC)⟩ := by
  obtain ⟨-, -, hrrOk, -, hq, hqF, -, -, -, -, -, -, hres⟩ := PutCode.wf_spec hW.wf
  obtain ⟨h144, heo, hff⟩ := PutCode.resOk_spec hres
  obtain ⟨SC, hwC, hcC⟩ := hW.conf
  obtain ⟨lvCR, hwCR, hcCR⟩ := hW.confRet
  have hnw := h.on.frame_noWrap
  have hE : SegWalk.errBytes = 104 := rfl
  have ha32 : a < 2 ^ 32 := by unfold maxCells at ha; omega
  have hvm : WordE m.dmem (c.slot P.q) v := h.frame.wordE hnw (by omega) hqF hv heo
  have hwf : (c.env m [] [] (Host.addrOf (k + P.jC)).toBitVec).WFRo :=
    h.on.env_wf (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match (c.env m [] [] (Host.addrOf (k + P.jC)).toBitVec) putS0 m :=
    h.on.handler_match (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hw1, hff1, hrsp1, -⟩ := errCallOk_spec hcC
  refine walk_then hpl hwC hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨hrdi, hrsi, hrdx, hrcx, -⟩ := call_args heo h hm1 hcC ha32 hrr hmr hrrOk
  refine memCallE h.on hwf hm1 hrsp1 hw1 hff1 hpc1 (((hC s.σ s.hm s.mem s.tb v).part fun (n : TextCalls c.rt c.S) ↦ n.conflict s.σ s.hm s.mem s.tb v).at _)
    (fun hrsp hk hs hW0 hpre ↦ ⟨by rw [hrsi]; exact hpre, by
      rw [hrsi]
      exact h.on.errArgs hrsp hk hs hW0 hrdi (by omega) hrcx (by omega) (.inl (by omega))
        (wordE_leaf hnw hs (by omega) hvm), by rw [hrdx]; exact hlt⟩)
    (ret' := fun x' eb hm' m' ↦ x' = s.mem ∧ ∃ f pc, NewErrAt m'.dmem (c.slot P.eo) f pc eb ∧
      c.PcIs pc ∧ (∀ i < 4, f i = some 0) ∧ ∀ b ∈ eb, b ∉ hm'.blocks x')
    (Wc := InRange (c.slot P.eo) errBytes) (fun m' hQ ↦ ?_) (slotRes_ok h.on heo (hff true))
    (fun st hs ↦ .done _ (PutPostF.stop ((hs.imp (h.on.leaf_wide hwf hm1 hw1 hff1 hrsi)).with ⟨_, hput⟩))) ?_
  · dsimp only at hQ
    rw [hrdi, hrsi] at hQ
    obtain ⟨eb, hdf, σ', hm', tb', h1, h2, h3, h4, h5, h6, h7, h8, h9, f, pc, hnew, hpcw, htag, hfr⟩ := hQ
    exact ⟨s.mem, eb, hdf, σ', hm', tb', h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl, f, pc, hnew,
      h.on.pcIs_call hwf hm1 hw1 hff1 hpcw, htag, hfr.1⟩
  intro st2 hpc2 x' eb σ' hm' tb' hon hstep ⟨hx', f, pc, hnew, hpcI, htag, hfr⟩ hfo hkeep hsv hfrm hs
  subst hx'
  have kl2 : KeepsLocals c hl m0 st2.data :=
    (h.keeps.trans hkeep).trans (keeps_call h.on heo (hff hl) (fun p hp ↦ hp) hfrm)
  have hst2 := Step.trans h.on0 h.on h.step hstep
  -- Direct tails: the return's walk to the error exit.
  by_cases hdir : P.direct = true
  · obtain ⟨⟨lvD, hwD, hcD⟩, -⟩ : DirectWalks P := by
      rcases hT with ⟨hd, -⟩ | ⟨hd, -⟩ | ⟨-, -, -, hD⟩
      · rw [hd] at hdir; cases hdir
      · rw [hd] at hdir; cases hdir
      · exact hD
    exact err_direct hpl (by omega) hput hpc2 hon hst2 kl2 (fresh_blocks hfr hfo) h.same.2.1
      h.same.2.2.1 (fun p hp hn ↦ (hfrm p hp hn).trans ((hs p (E3.not_leafW_ret hnw hp)).trans
        (h.frame p hp hn))) hnew htag hpcI hwD hcD
  have hdir' : P.direct = false := by simpa using hdir
  have he144 : P.eo = 144 := h144.resolve_left hdir
  have hwf2 : (c.env st2.data [] [] 0).WFRo :=
    hon.env_wf (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm2 : Match (c.env st2.data [] [] 0) putS0 st2.data :=
    hon.handler_match (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
  have hok : ∀ lf ∈ lvCR, confRetOk P hl lf = true := fun lf hlf ↦ List.all_eq_true.mp hcCR lf hlf
  refine walk_cases hpl hwCR hwf2 (fun lf hlf ↦ by
    rcases confRetOk_at (hok lf hlf) with e | e <;> rw [e] <;> trivial) hpc2 hm2
    fun lf hlf st3 ⟨hm3, hcs, hpc3⟩ ↦ ?_
  have hlf' := hok lf hlf
  simp only [confRetOk, isStop, hasC, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlf'
  rcases hlf' with ⟨-, hcond⟩ | ⟨hstop, hst⟩
  · have hT : (okAt P.eo).eval (c.env st2.data [] [] 0) = true := by
      rcases hcond with hc' | hc'
      · exact cond_of hcs hc'
      · have := cond_of hcs hc'
        simpa [SBool.eval] using this
    rw [okAt_of_err hnew] at hT
    cases hT
  · rw [hstop] at hpc3
    rw [he144] at hnew
    unfold stagedAt at hst
    rw [hdir'] at hst
    rcases hT with ⟨-, hd, htE, ⟨SSt, hwSt, hcSt⟩, ⟨SE, hwE, hcE⟩⟩ | ⟨-, he, htE, hiSt, -⟩ |
      ⟨hd, -⟩
    · rw [hd] at hst
      rw [htE]
      simp only [Bool.false_eq_true, ↓reduceIte] at hst
      obtain ⟨hon3, kl3, hlift3, hE3⟩ := staged_leaf hon hm3 hst (by decide)
      exact (err_472 hpl hwSt hcSt hwE hcE hput hpc3 hon3 (hlift3 hst2) (kl2.trans kl3)
        (fresh_blocks hfr hfo) h.same.2.1 h.same.2.2.1 hE3 hnew htag hpcI).mono
        fun _ h ↦ PutPostF.of_nDirect h hdir'
    · rw [he] at hst
      rw [htE]
      simp only [Bool.false_eq_true, ↓reduceIte] at hst
      rw [hiSt] at hpc3
      obtain ⟨hon3, kl3, hlift3, hE3⟩ := staged_leafE hon hm3 hst (by decide)
      exact (err_472E hpl hput hpc3 hon3 (hlift3 hst2) (kl2.trans kl3)
        (fresh_blocks hfr hfo) h.same.2.1 h.same.2.2.1 hE3 hnew htag hpcI).mono
        fun _ h ↦ PutPostF.of_nDirect h hdir'
    · rw [hd] at hdir'; cases hdir'

/-- **The registers of the `Mem`** at a continuation (`memRegs`), `mr` holding it at the walk's
start `m` where `kept` says so. -/
theorem memRegs_spec {P : PutCode} {kept : Bool} {m : MachineData} {ret : BitVec 64} {S : SState}
    {st : MachineData} (hm : Match (c.env m [] [] ret) S st) (hr : memRegs P kept S = true)
    (hmr : kept = true → reg m P.mr = c.ma) : ∀ x ∈ P.rm, reg st x = c.ma := by
  intro x hx
  have hb2 : (c.env m [] [] ret).regions[2]? = some (c.ma, memBytes) := rfl
  have := List.all_eq_true.mp hr x hx
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with h1 | ⟨⟨h1, rfl⟩, h2⟩
  · exact (hm.regs x _ h1).trans ((eval_ptr hb2 0).trans (BitVec.add_zero _))
  · exact (hm.regs _ _ h1).trans (hmr h2)

omit [Host] in
/-- A leaf of `afterLeafOk`'s stops at `iN` or calls `Mem::spread` back at `jS`. -/
theorem afterLeafOk_stop {P : PutCode} {lf : Leaf} (h : afterLeafOk P hl lf = true) :
    lf.stop = .call memSpreadLabel P.jS ∨ lf.stop = .at P.iN := by
  simp only [afterLeafOk, isStop, hasC, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact .inl h.1.1.1.1
  · exact .inr h.1.1.1.1.1

omit [Host] in
/-- A leaf of `spreadRetOk`'s stops at a directive. -/
theorem spreadRetOk_at {P : PutCode} {lf : Leaf} (h : spreadRetOk P hl lf = true) :
    lf.stop = .at P.iN2 ∨ lf.stop = .at P.iE := by
  simp only [spreadRetOk, isStop, hasC, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact .inl h.1.1.1.1
  · exact .inr h.1.1

/-- **After the store** (from `iA`, the `Mem` in `mr`): the loop at `s1`, the cell `a` stored;
the `linked` flag `lkd`; the put `Mem::spread` of `s1`'s `Mem` if linked, else `s1`'s `Mem`. Then a
stop, the error exit, or a continuation with `PutPost`. -/
theorem put_after (hpl : Placed ExecuteMem.code k) (hSp : MemSpreadSpec c.rt c.S)
    {P : PutCode} (hW : PutCore P hl) (hT : PutTail P)
    {s0 s s1 : LS} {m0 m1 m : MachineData} (h : PutSt c hl s0 L m0 P.rs m1 s1 m P.eo) {a : Nat}
    {v : E} (ha : a < maxCells) (hrr : P.rr.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 a)
    (hmr : P.mrKept = true → reg m P.mr = c.ma) (hv : WordE m1.dmem (c.slot P.qS) v)
    (hrk : ∀ p ∈ P.rk, reg m p.1 = p.2.eval (c.env m1 [] [] 0)) {lkd : Bool}
    (hlk : CmpOp.apply .eq .W8 (reg m P.lk) (BitVec.ofNat 64 1) = lkd)
    (hput : s.mem.put a v = if lkd then s1.mem.spread a v else .ok s1.mem) :
    Eventually (step1 Host.exe) (PutPostF c k hl s0 L m0 P P.eo P.tE m1 s a v)
      ⟨m, Host.addrOf (k + P.iA)⟩ := by
  obtain ⟨-, -, hrrOk, -, -, -, -, -, -, hcs, -, hrkOk, hres⟩ := PutCode.wf_spec hW.wf
  obtain ⟨h144, heo, hff⟩ := PutCode.resOk_spec hres
  have hE : SegWalk.errBytes = 104 := rfl
  obtain ⟨lvA, hwA, hcA⟩ := hW.after
  obtain ⟨lvSR, hwSR, hcSR⟩ := hW.spreadRet
  have hnw := h.on.frame_noWrap
  have ha32 : a < 2 ^ 32 := by unfold maxCells at ha; omega
  have hcsr : ∀ x ∈ P.rs, calleeSaved x = true ∨ P.svKey x = true := fun x hx ↦
    hcs.1 x (List.mem_append_left _ hx)
  set env := c.env m [] [] (Host.addrOf (k + P.jS)).toBitVec with henv
  have hwf : env.WFRo :=
    h.on.env_wf (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match env putS0 m :=
    h.on.handler_match (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
  have hlink : (linkC P.lk).eval env = lkd := hlk
  have hokA : ∀ lf ∈ lvA, afterLeafOk P hl lf = true := fun lf hlf ↦ List.all_eq_true.mp hcA lf hlf
  refine walk_cases hpl hwA hwf (fun lf hlf ↦ by
    rcases afterLeafOk_stop (hokA lf hlf) with e | e <;> rw [e] <;> trivial) rfl hm
    fun lf hlf st1 ⟨hm1, hcnd, hpc1⟩ ↦ ?_
  have hlf' := hokA lf hlf
  simp only [afterLeafOk, isStop, hasC, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlf'
  rcases hlf' with ⟨⟨⟨⟨hstop, hc⟩, hcall⟩, -⟩, hkrS⟩ | ⟨⟨⟨⟨⟨hstop, hc⟩, hq'⟩, hrm⟩, hkr⟩, hld⟩
  rotate_left
  · -- Not linked: the continuation `iN`, the put `s1`'s `Mem`.
    have hl0 : lkd = false := by
      rcases hc with hc | hc
      · have := cond_of hcnd hc; rwa [hlink] at this
      · have := cond_of hcnd hc
        simp only [SBool.eval, hlink, Bool.not_eq_true'] at this
        exact this
    rw [hstop] at hpc1
    obtain ⟨hst1, -⟩ := h.quiet hwf hm1 hq' (fun x hx ↦ hx)
    have hd1 : st1.data.dmem = m.dmem := by
      have hq0 := hq'
      simp only [quietLeaf, Bool.and_eq_true, beq_iff_eq] at hq0
      exact hm1.dmem_eq_ro hwf hq0.1.1
    refine .done _ ⟨.inr (.inr ⟨.inl hpc1, s1, hst1, ?_, memRegs_spec hm1 hrm hmr,
      fun p hp ↦ (keeps_reg hm1 hkr (List.mem_map_of_mem hp)).trans (hrk p hp),
      .inl ⟨hpc1, fun p hp w hw ↦ ?_⟩⟩), .inr fun _ p hp hn _ ↦ hst1.frame p hp hn⟩
    · rw [hput, hl0]; rfl
    · have hx := List.all_eq_true.mp hld p hp
      rw [beq_iff_eq] at hx
      rw [show reg st1.data p.1 = _ from hm1.regs p.1 _ hx]
      rw [hd1] at hw
      exact E3.slot_load hw
  -- Linked: `Mem::spread`.
  have hl0 : lkd = true := by
    rcases hc with hc | hc
    · have := cond_of hcnd hc; rwa [hlink] at this
    · have := cond_of hcnd hc
      simp only [SBool.eval, hlink, Bool.not_eq_false'] at this
      exact this
  rw [hl0] at hput
  simp only [↓reduceIte] at hput
  rw [hstop] at hpc1
  obtain ⟨hw1, hff1, hrsp1, -, -, -, -, -, hq, hqF, -⟩ := errCallOk_spec hcall
  have hvm : WordE m.dmem (c.slot P.qS) v := h.frame.wordE hnw (by omega) hqF hv heo
  obtain ⟨hrdi, hrsi, hrdx, hrcx, -⟩ := call_args heo h hm1 hcall ha32 hrr hmr hrrOk
  refine memCallE h.on hwf hm1 hrsp1 hw1 hff1 hpc1 (((hSp s1.σ s1.hm s1.mem s1.tb v).part fun (n : TextCalls c.rt c.S) ↦ n.spread s1.σ s1.hm s1.mem s1.tb v).at _)
    (fun hrsp hk hs hW0 hpre ↦ ⟨by rw [hrsi]; exact hpre, by
      rw [hrsi]
      exact h.on.errArgs hrsp hk hs hW0 hrdi (by omega) hrcx (by omega) (.inl (by omega))
        (wordE_leaf hnw hs (by omega) hvm)⟩)
    (ret' := fun x' eb hm' m' ↦
      (s1.mem.spread a v = .ok x' ∧ eb = [] ∧ WordAt m'.dmem (c.slot P.eo) 8 (2 ^ 64 - 1)) ∨
      (∃ fl, s1.mem.spread a v = .error fl ∧ ∃ f pc, NewErrAt m'.dmem (c.slot P.eo) f pc eb ∧
        c.PcIs pc ∧ (∀ i < 4, f i = some 0) ∧ ∀ b ∈ eb, b ∉ hm'.blocks x'))
    (Wc := InRange (c.slot P.eo) errBytes) (fun m' hQ ↦ ?_) (slotRes_ok h.on heo (hff true))
    (fun st hs ↦ .done _ (PutPostF.stop (hs.imp fun ⟨⟨e, he⟩, hw⟩ ↦ ⟨⟨e, hput.trans (by rw [← hrdx]; exact he)⟩, h.on.leaf_wide hwf hm1 hw1 hff1 hrsi hw⟩))) ?_
  · dsimp only at hQ
    rw [hrdi, hrsi, hrdx] at hQ
    cases hsp : s1.mem.spread a v with
    | ok x' =>
      rw [hsp] at hQ
      obtain ⟨hdf, σ', hm', tb', h1, h2, h3, h4, h5, h6, h7, h8, h9, hr⟩ := hQ
      exact ⟨x', [], hdf, σ', hm', tb', h1, h2, h3, h4, h5, h6, h7, h8, h9, .inl ⟨rfl, rfl, hr⟩⟩
    | error fl =>
      rw [hsp] at hQ
      obtain ⟨x', eb, hdf, σ', hm', tb', h1, h2, h3, h4, h5, h6, h7, h8, h9, f, pc, hnew, hpcw,
        htag, hfr⟩ := hQ
      exact ⟨x', eb, hdf, σ', hm', tb', h1, h2, h3, h4, h5, h6, h7, h8, h9,
        .inr ⟨fl, rfl, f, pc, hnew, h.on.pcIs_call hwf hm1 hw1 hff1 hpcw, htag, hfr⟩⟩
  intro st2 hpc2 x' eb σ' hm' tb' hon hstep hret hfo hkeep hsv hfrm hs
  have kl2 : KeepsLocals c hl m0 st2.data :=
    (h.keeps.trans hkeep).trans (keeps_call h.on heo (hff hl) (fun p hp ↦ hp) hfrm)
  have hst2 := Step.trans h.on0 h.on h.step hstep
  -- Direct tails: an error, the return's walk to the error exit.
  by_cases hdE : P.direct = true ∧ ∃ fl, s1.mem.spread a v = .error fl
  · obtain ⟨hdir, fl0, hfl0⟩ := hdE
    rcases hret with ⟨hsp, -, -⟩ | ⟨fl, hsp, f, pc, hnew, hpcI, htag, hfr⟩
    · rw [hsp] at hfl0; cases hfl0
    · obtain ⟨-, ⟨lvD, hwD, hcD⟩⟩ : DirectWalks P := by
        rcases hT with ⟨hd, -⟩ | ⟨hd, -⟩ | ⟨-, -, -, hD⟩
        · rw [hd] at hdir; cases hdir
        · rw [hd] at hdir; cases hdir
        · exact hD
      exact err_direct hpl (by omega) (hput.trans hsp) hpc2 hon hst2 kl2 (fresh_blocks hfr hfo)
        h.same.2.1 h.same.2.2.1 (fun p hp hn ↦ (hfrm p hp hn).trans
          ((hs p (E3.not_leafW_ret hnw hp)).trans (h.frame p hp hn))) hnew htag hpcI hwD hcD
  have hwf2 : (c.env st2.data [] [] 0).WFRo :=
    hon.env_wf (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm2 : Match (c.env st2.data [] [] 0) putS0 st2.data :=
    hon.handler_match (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
  have hokS : ∀ lf ∈ lvSR, spreadRetOk P hl lf = true := fun lf hlf ↦
    List.all_eq_true.mp hcSR lf hlf
  refine walk_cases hpl hwSR hwf2 (fun lf hlf ↦ by
    rcases spreadRetOk_at (hokS lf hlf) with e | e <;> rw [e] <;> trivial) hpc2 hm2
    fun lf hlf st3 ⟨hm3, hcs3, hpc3⟩ ↦ ?_
  have hlf' := hokS lf hlf
  simp only [spreadRetOk, isStop, hasC, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlf'
  rcases hlf' with ⟨⟨⟨⟨hstop, hcok⟩, hq3⟩, hrm⟩, hkr3⟩ | ⟨⟨hstop, hcok⟩, hst⟩
  · -- `Ok`: the continuation `iN2`.
    have hokT : (okAt P.eo).eval (c.env st2.data [] [] 0) = true := by
      rcases hcok with hc' | hc'
      · exact cond_of hcs3 hc'
      · have := cond_of hcs3 hc'
        simpa [SBool.eval] using this
    rcases hret with ⟨hsp, rfl, -⟩ | ⟨fl, -, f, pc, hnew, -⟩
    · rw [hstop] at hpc3
      obtain ⟨hst3, -, hreg2⟩ := h.of_callSv hm1 (errCallOk_spec hcall).2.2.2.2.2.2.2.1
        (fun x hx ↦ hx) hcsr (fun t ht ↦ (hcs.2.1 t ht).1) (errCallOk_spec hcall).2.2.2.2.2.2.2.2.2.2
        hon hstep ⟨rfl, rfl, rfl, rfl, rfl⟩ hkeep hsv hfrm (fun p hp ↦ hp) hs heo (hff hl) hwf2 hm3
        hq3
      exact .done _ ⟨.inr (.inr ⟨.inr hpc3, _, hst3, hput.trans hsp,
        memRegs_spec hm3 hrm fun hk ↦ by
          simp only [Bool.and_eq_true] at hk
          exact (hreg2 _ (memR_iff.mp hk.2) hcs.2.2).trans (hmr hk.1),
        fun p hp ↦ (keeps_reg hm3 hkr3 (List.mem_map_of_mem hp)).trans
          ((hsv.1 p.1 (hrkOk p hp).1).trans
            ((keeps_reg hm1 hkrS (List.mem_map_of_mem hp)).trans (hrk p hp))), .inr hpc3⟩),
        .inr fun _ p hp hn _ ↦ hst3.frame p hp hn⟩
    · rw [okAt_of_err hnew] at hokT
      cases hokT
  · -- An error: staged at `752(%rsp)`, then the exit.
    have hokF : (okAt P.eo).eval (c.env st2.data [] [] 0) = false := by
      rcases hcok with hc' | hc'
      · exact cond_of hcs3 hc'
      · have := cond_of hcs3 hc'
        simpa [SBool.eval] using this
    rcases hret with ⟨-, -, hok1⟩ | ⟨fl, hsp, f, pc, hnew, hpcI, htag, hfr⟩
    · rw [okAt_of_ok hok1] at hokF
      cases hokF
    · have hdir' : P.direct = false := by
        cases hd : P.direct
        · rfl
        · exact absurd ⟨hd, fl, hsp⟩ hdE
      have he144 : P.eo = 144 := h144.resolve_left (by rw [hdir']; decide)
      rw [he144] at hnew
      rw [hstop] at hpc3
      unfold stagedAt at hst
      rw [hdir'] at hst
      rcases hT with ⟨-, hd, htE, -, ⟨SE, hwE, hcE⟩⟩ | ⟨-, he, htE, -, hiE⟩ | ⟨hd, -⟩
      · rw [hd] at hst
        rw [htE]
        simp only [Bool.false_eq_true, ↓reduceIte] at hst
        obtain ⟨hon3, kl3, hlift3, hE3⟩ := staged_leaf hon hm3 hst (by decide)
        exact (err_760 hpl hwE hcE (hput.trans hsp) hpc3 hon3 (hlift3 hst2) (kl2.trans kl3)
          (fresh_blocks hfr hfo) h.same.2.1 h.same.2.2.1 hE3 hnew htag hpcI).mono
          fun _ h ↦ PutPostF.of_nDirect h hdir'
      · rw [he] at hst
        rw [htE]
        simp only [Bool.false_eq_true, ↓reduceIte] at hst
        rw [hiE] at hpc3
        obtain ⟨hon3, kl3, hlift3, hE3⟩ := staged_leafE hon hm3 hst (by decide)
        exact (err_760E hpl (hput.trans hsp) hpc3 hon3 (hlift3 hst2) (kl2.trans kl3)
          (fresh_blocks hfr hfo) h.same.2.1 h.same.2.2.1 hE3 hnew htag hpcI).mono
          fun _ h ↦ PutPostF.of_nDirect h hdir'
      · rw [hd] at hdir'; cases hdir'

end

end ProverX64V3Clmul.Execute.WalkMem.E2
