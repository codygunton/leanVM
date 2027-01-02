module

public import ProverAsm.Bus.X64.Balance.Entry
public import ProverAsm.Bus.X64.Balance.Quiet
public import ProverAsm.Bus.X64.Balance.Stops
public import ProverAsm.Commit.X64.Absorb.Div
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import ProverAsm.Runtime.X64.CallRule

/-!
# `leaf::prove_balance`: from the start to `c46`

From `BalanceInputs` (`start_at`) the walk `w0` divides the bytecode's length `16 · 2^logBytecode` (ghost 27) by its
sixteenth, 64-bit or, both below `2^32`, 32-bit: before it the start's ghosts 31 and 32 are set to the quotient `16`
and the remainder `0` (`At2.update`), which `step_div` gives RAX and RDX. The walks after it (`wD23`, `wD33`) call
`malloc` for the 16 tuples' 256 bytes, so the run is at `c46` (`entry_step`), or a panic's stop.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Commit.X64.Absorb
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Commit.X64 (unm_of_kept)

set_option Elab.async false

@[expose] public section

/-- At the start: the direction flag clear. -/
def P0 : (Nat → BitVec 64) → MachineData → Prop := fun _ d => d.df = false

/-- **At `c46`**: the stack arguments' ghosts the start's (`ArgsG`); the remainder (ghost 35) zero, the block's
bytes (36) `256`; the `ProverState` as at the entry; RAX (ghost 33) null with the live
blocks as at the entry, or a new live block of 256 bytes, 16-aligned. -/
def P46 [Host] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ ArgsG g m0 ∧ g 35 = 0 ∧ (g 36).toNat = 256 ∧ ∃ σ1, RtAt rt σ0 m0 σ1 d ∧ PsKept σ0 m0 a σ1 d ∧
    ((g 33 = 0 ∧ σ1.live = σ0.live ∧ Host.refuses) ∨
      (g 33 ≠ 0 ∧ σ1.live = (g 33, 256) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 33) 256 ∧ (g 33).toNat % 16 = 0))

/-- A logical shift right by 4. -/
theorem shr4_apply (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (x.toNat / 16) := by
  have : BinOp.apply .shr .W64 x (BitVec.ofNat 64 4) = x >>> 4 := by
    simp [BinOp.apply, low, ext, shiftCount, shiftMask]
  rw [this]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData}

/-- **The bytecode's length as the walks see it**: ghost 27, `2^logBytecode · 16`. -/
theorem len_ghost (h : BalanceInputs rt S σ0 a m0) :
    (startG m0 27).toNat = 2 ^ a.L.logBytecode * 16 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h5, -⟩ := h.inputsAt
  rw [arg_toNat h.args (k := 4) (by decide), h5, h.len]
  rfl

/-- The ghosts of the walks after the division: the start's, the quotient `16` at 31, the remainder `0` at 32. -/
abbrev g1 (m0 : MachineData) : Nat → BitVec 64 :=
  setG (setG (startG m0) 31 (BitVec.ofNat 64 16)) 32 (BitVec.ofNat 64 0)

theorem c0_regions_g1 {d : MachineData} : (c0.envAt k (g1 m0) d).regions = startRegions m0 := by
  show c0.regions (g1 m0) = _
  rw [regions_setG (by decide), regions_setG (by decide)]
  rfl

omit [Host] in
/-- **RSP at a cut** whose first region is the frame, with RSP 8 into it. -/
theorem cut_rsp [Host] {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H c P g st (rtRel σ0.own))
    (h0 : c.rs[0]? = some (17, fsz + 72)) (hr : c.S.reg .rsp = some (.ptr 0 8)) :
    rspOf st.data = rspOf m0 - BitVec.ofNat 64 fsz + 8#64 := by
  rw [show rspOf st.data = _ from hA.m.regs .rsp _ hr]
  show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
  rw [Env.base_eq (region0 hA h0)]
  rfl

/-- **The start to `c46`**: from `BalanceInputs`, with `malloc`'s contract on `Sr` bytes of stack below the frame,
the run is at `c46`, the return of that call. The panics before it (1244, 28) are not reached: the bytecode has sixteen
columns. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalanceInputs rt S σ0 a m0) (hi : rt.Inv σ0 m0.dmem) :
    Eventually (step1 Host.exe) (fun st => ∃ c, Reaches ⟨m0, Host.addrOf (k + c0.i)⟩ c ∧ Returned k 45 "malloc" c st ∧
      ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c46 (P46 rt σ0 m0 a) g st (rtRel σ0.own)) ⟨m0, Host.addrOf
          (k + c0.i)⟩ := by
  have hS : fsz ≤ S := by omega
  have hdf : m0.df = false := (pre_frame h.toBalanceEntry).1
  have hn := len_ghost h
  have hpos : 0 < 2 ^ a.L.logBytecode := Nat.two_pow_pos _
  have hN : 2 ^ a.L.logBytecode * 16 < 2 ^ 64 := hn ▸ (startG m0 27).isLt
  have hL : startG m0 27 = BitVec.ofNat 64 (2 ^ a.L.logBytecode * 16) := by
    rw [← hn]; exact ((BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)).symm
  have hB : BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ a.L.logBytecode * 16)) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (2 ^ a.L.logBytecode) := by
    rw [shr4_apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN, Nat.mul_div_cancel _ (by decide)]
  have hq : 2 ^ a.L.logBytecode * 16 / 2 ^ a.L.logBytecode = 16 := Nat.mul_div_cancel_left _ hpos
  have hr : 2 ^ a.L.logBytecode * 16 % 2 ^ a.L.logBytecode = 0 := Nat.mul_mod_right _ _
  have hA0 := start_at (k := k) h.toBalanceEntry hS (P := P0) hdf
  have hA1 : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c0 P0 (g1 m0) ⟨m0, Host.addrOf (k + c0.i)⟩ (rtRel σ0.own) :=
    (hA0.update (j := 31) (x := BitVec.ofNat 64 16) (by decide) (by decide) c0_free31 (fun _ => Iff.rfl)
      hdf).update (j := 32) (x := BitVec.ofNat 64 0) (by decide) (by decide) c0_free32 (fun _ => Iff.rfl) hdf
  have e27 : (c0.envAt k (g1 m0) m0).vars 27 = BitVec.ofNat 64 (2 ^ a.L.logBytecode * 16) := by
    show setG (setG (startG m0) 31 (BitVec.ofNat 64 16)) 32 (BitVec.ofNat 64 0) 27 = _
    rw [setG_ne (by decide), setG_ne (by decide), hL]
  have e31 : (c0.envAt k (g1 m0) m0).vars 31 = BitVec.ofNat 64 16 := by
    show setG (setG (startG m0) 31 (BitVec.ofNat 64 16)) 32 (BitVec.ofNat 64 0) 31 = _
    rw [setG_ne (by decide), setG_eq]
  have e32 : (c0.envAt k (g1 m0) m0).vars 32 = BitVec.ofNat 64 0 := by
    show setG (setG (startG m0) 31 (BitVec.ofNat 64 16)) 32 (BitVec.ofNat 64 0) 32 = _
    rw [setG_eq]
  -- `malloc`'s call, after either division
  have hcall : ∀ {σ : List (Nat × Sym)} {Sy : SState} {st1 : MachineState},
      callOk2 σ [(.rax, 33)] [] c0 c46 7 Sy limE [] [] = true →
      (c0.dirty ++ limE).all (covered σ (exOf [(.rax, 33)] []) c0 c46) = true →
      writesWithin Sy limE = true → (∀ j < 8, sv σ (23 + j) = .var (23 + j)) → Sy.reg .rdi =
          some (.bin .shl .W64 (.var 31) (.lit 4)) →
      Sy.reg .rsp = some (.ptr 0 0) → (sv σ 35).eval (c0.envAt k (g1 m0) m0) = 0 →
      ((sv σ 36).eval (c0.envAt k (g1 m0) m0)).toNat = 256 →
      Match (c0.envAt k (g1 m0) m0) Sy st1.data →
      Stop.Ok (c0.envAt k (g1 m0) m0) k st1 (.call "malloc" 46) → Reaches ⟨m0, Host.addrOf (k + c0.i)⟩ st1 →
      Eventually (step1 Host.exe) (fun st => ∃ c, Reaches ⟨m0, Host.addrOf (k + c0.i)⟩ c ∧ Returned k 45 "malloc" c st ∧
        ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c46 (P46 rt σ0 m0 a) g st (rtRel σ0.own)) st1 := by
    intro σ Sy st1 hok hcov hw hσa hrdiS hrspS h35 h36 hm hpc hreach
    have hk1 : Kept (m0.dmem) st1.data.dmem := hm.kept_ro hA1.wf
    have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := Kept.toRel hk1
    have hrsp := call_rsp hA1 rfl hm hrspS
    have hrt1 := rtAt_leaf h.toBalanceEntry hS hA1 rfl hm hw (rtAt_entry h.toBalanceEntry hi)
    have hPc := callee_rtPre h.toBalanceEntry hSr hrsp hk0 hrt1
    have hrdi : (reg st1.data .rdi).toNat = 256 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdiS]
      show (BinOp.apply .shl .W64 ((c0.envAt k (g1 m0) m0).vars 31) (BitVec.ofNat 64 4)).toNat = 256
      rw [e31]
      decide
    refine Eventually.mono (eventually_reaches (At2.call (B := c46) (H' := Hp σ0 m0) (P' := P46 rt σ0 m0 a) hA1 hm hpc (hmal σ0)
      ⟨hPc, by rw [hrdi]; decide, ProverAsm.Runtime.CallRule.of_sub h.toBalanceEntry.align hrsp (by decide) (hm.df.trans hdf)⟩ rfl (σ := σ) (res := [(.rax, 33)]) (resM := []) (p := 7) (lim :=
        limE) (clim := []) (cp := [])
      (Rc := fun q => σ0.own q ∨ scratch st1.data Sr q ∨ False ∨ (st1.data.dmem.get? q).isNone)
      hok ?_)) fun st2 ⟨h2, hr2⟩ => ⟨st1, hreach, ⟨hpc.1, hpc.2, hr2, h2.pc.trans hpc.2.symm, by
        rw [cut_rsp h2 rfl rfl, hrsp]⟩, _, h2⟩
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    have hpost := hal.1
    refine ⟨?_, (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 33)] []) (gC_gok _ _ _ _ _)
        (by rw [List.append_nil]; exact hcov) h)) (fun h => .inr (.inl h)), ?_⟩
    · exact rt_call_eff h.toBalanceEntry hSr hA1 rfl hrsp hk1 hrt1 hpost (fun _ h => h.elim) (fun _ _ _ _ _ _ h => h)
        (fun r b n hr => start_regions_ok h.toBalanceEntry hS r b n (c0_regions_g1 ▸ hr))
    have hl1 : ∀ b ∈ σ0.live, b ∈ σ1.live := fun b hb => by
      rcases hal.2.1 with ⟨-, hl, -⟩ | ⟨-, -, -, hl⟩ <;> rw [hl]
      · exact hb
      · exact List.mem_cons_of_mem _ hb
    refine ⟨hdf2, fun j hj => ?_, h35, h36, σ1, ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.got, hpost.threads⟩, fun a h => ?_⟩,
      (psKept_entry.leaf h.toBalanceEntry hS hA1 rfl hm hw).rtCall h.toBalanceEntry hSr hrt1 hrsp hpost (fun _ _ h =>
        h) hl1 hk0 hal.2.2
        (fun b hb => by
        rcases hal.2.1 with ⟨-, hl, -⟩ | ⟨-, hH, -, hl⟩ <;> rw [hl] at hb
        · exact .inl hb
        rcases List.mem_cons.mp hb with rfl | hb
        swap
        · exact .inl hb
        refine .inr fun x hx => ?_
        obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
        rcases (hH.2.2 i hi).1 with h1 | h1 | h1
        · exact hrt1.2.2 _ h1
        · exact hk0.isNoneRt h1
        · exact h1.elim), ?_⟩
    · -- the arguments' ghosts: neither the result's nor rebound
      show gC σ [(.rax, 33)] [] (c0.envAt k (g1 m0) m0) st2.data (23 + j) = _
      have hf : ([(Reg64.rax, 33)] : List (Reg64 × Nat)).find? (fun q => q.2 == 23 + j) = none := by
        simp only [List.find?_cons, List.find?_nil]
        rw [show (33 == 23 + j) = false from beq_false_of_ne (by omega)]
      unfold gC
      rw [hf, List.find?_nil]
      show (sv σ (23 + j)).eval _ = _
      rw [hσa j hj]
      show setG (setG (startG m0) 31 (BitVec.ofNat 64 16)) 32 (BitVec.ofNat 64 0) (23 + j) = _
      rw [setG_ne (by omega), setG_ne (by omega)]
    · rcases hpost.2.2.2.2.1 a h with h | h | h
      · exact .inl h
      · exact hk0.isNoneRt h
      · exact h.elim
    · show (reg st2.data .rax = 0 ∧ _) ∨ (reg st2.data .rax ≠ 0 ∧ _)
      rw [hrdi] at hal
      rcases hal.2.1 with ⟨h0, hl⟩ | ⟨h0, hH, hal16, hl⟩
      · exact .inl ⟨h0, hl⟩
      · refine .inr ⟨h0, hl, ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩, hal16 4 (by decide) (by decide)⟩
        rcases (hH.2.2 i hi).1 with h | h | h
        · exact .inl h
        · exact hk0.isNoneRt h
        · exact h.elim
  -- the call is reached
  suffices hlf : Eventually (step1 Host.exe) (fun st1 => ∃ (σ : List (Nat × Sym)) (Sy : SState),
      callOk2 σ [(.rax, 33)] [] c0 c46 7 Sy limE [] [] = true ∧
      (c0.dirty ++ limE).all (covered σ (exOf [(.rax, 33)] []) c0 c46) = true ∧
      writesWithin Sy limE = true ∧ (∀ j < 8, sv σ (23 + j) = .var (23 + j)) ∧ Sy.reg .rdi =
          some (.bin .shl .W64 (.var 31) (.lit 4)) ∧
      Sy.reg .rsp = some (.ptr 0 0) ∧ (sv σ 35).eval (c0.envAt k (g1 m0) m0) = 0 ∧
      ((sv σ 36).eval (c0.envAt k (g1 m0) m0)).toNat = 256 ∧
      Match (c0.envAt k (g1 m0) m0) Sy st1.data ∧
      Stop.Ok (c0.envAt k (g1 m0) m0) k st1 (.call "malloc" 46)) ⟨m0, Host.addrOf (k + c0.i)⟩ from
    (eventually_reaches hlf).bind fun st1 ⟨⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hr⟩ =>
      hcall h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hr
  refine At2.walk hp hA1 (cuts := cuts) (jt := jumpTargets) w0 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have hc := hc.1
    simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, Sym.eval] at hc
    rw [e27, hB] at hc
    exact absurd (by simpa using hc) (ofNat_ne (by omega : 2 ^ a.L.logBytecode < 2 ^ 64) hpos)
  · -- the 32-bit `div`: both operands below `2^32`
    obtain ⟨d, pc⟩ := st'
    change pc = Host.addrOf (k + 33) at hpc
    subst hpc
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval] at hc1
    rw [e27, hB, shr_or_eq_zero hN (by omega)] at hc1
    have h32 : 2 ^ a.L.logBytecode * 16 < 2 ^ 32 ∧ 2 ^ a.L.logBytecode < 2 ^ 32 := of_decide_eq_true hc1
    obtain ⟨hq32, hr32⟩ := div32_apply _ _ h32.1 h32.2
    have hrax := hm.regs .rax _ w0_div32.1
    have hrdx := hm.regs .rdx _ w0_div32.2.1
    have hrbx := hm.regs .rbx _ w0_div32.2.2
    simp only [Sym.eval] at hrax hrdx hrbx
    rw [e27] at hrax hrbx
    rw [hB] at hrbx
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rbx) (i := 31) (j := 32) (placed_infix hp code33) hm
      (by rw [hrdx]; rfl) (by rw [hrbx]; exact low32_ne h32.2 hpos)
      (by rw [hrax, hrbx, hq32, hq]; exact e31) (by rw [hrax, hrbx, hr32, hr]; exact e32)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_then hp wD33 hA1.wf ⟨trivial, rfl, trivial⟩ (by rw [hps]) hms
      ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    · have hc1 := hc1.1
      simp only [SBool.eval, CmpOp.apply, Sym.eval] at hc1
      rw [e31] at hc1
      exact absurd hc1 (by decide)
    exact .done _ ⟨_, _, e33_ok.1, e33_ok.2.1, e33_ok.2.2, by decide, wD_malloc_rdi.2.1, wD_malloc_rdi.2.2.2,
      by show UnOp.apply .trunc .W32 ((c0.envAt k (g1 m0) m0).vars 32) = 0; rw [e32]; rfl,
      by show (BinOp.apply .shl .W64 ((c0.envAt k (g1 m0) m0).vars 31) (BitVec.ofNat 64 4)).toNat = 256
         rw [e31]; decide, hm1, hpc1⟩
  · -- the 64-bit `div`
    obtain ⟨d, pc⟩ := st'
    change pc = Host.addrOf (k + 23) at hpc
    subst hpc
    obtain ⟨hq64, hr64⟩ := div64_apply (2 ^ a.L.logBytecode * 16) (2 ^ a.L.logBytecode) hN (by omega)
    have hrax := hm.regs .rax _ w0_div64.1
    have hrdx := hm.regs .rdx _ w0_div64.2.1
    have hrbx := hm.regs .rbx _ w0_div64.2.2
    simp only [Sym.eval] at hrax hrdx hrbx
    rw [e27] at hrax hrbx
    rw [hB] at hrbx
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rbx) (i := 31) (j := 32) (placed_infix hp code23) hm
      (by rw [hrdx]; rfl) (by rw [hrbx]; exact ofNat_ne (by omega) hpos)
      (by rw [hrax, hrbx, hq64, hq]; exact e31) (by rw [hrax, hrbx, hr64, hr]; exact e32)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_then hp wD23 hA1.wf ⟨rfl, trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_, trivial⟩
    · exact .done _ ⟨_, _, e23_ok.1, e23_ok.2.1, e23_ok.2.2, by decide, wD_malloc_rdi.1, wD_malloc_rdi.2.2.1, e32,
        by show (BinOp.apply .shl .W64 ((c0.envAt k (g1 m0) m0).vars 31) (BitVec.ofNat 64 4)).toNat = 256
           rw [e31]; decide, hm1, hpc1⟩
    · have hc1 := hc1.1
      simp only [SBool.eval, CmpOp.apply, Sym.eval] at hc1
      rw [e31] at hc1
      exact absurd hc1 (by decide)

end

end

end ProverAsm.Bus.X64.Balance
