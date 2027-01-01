module

public import ProverAsm.Witness.X64.BlockLanes.Slot.Copy0Loop
public import ProverAsm.Witness.X64.Tramp.Fc.RoundCopy
public import ProverAsm.Runtime.X64.CallRule

/-!
# The slot's first copy

From directive `382`, `block_lanes_into` copies the state's 102400 bytes (`u`, the frame word `8`)
into the slot's round `0`, at its base `D` (the frame word `32`): `memcpy` of the `h` bytes up to the
next 64-byte boundary, the loop of non-temporal stores over `rbOf h` bytes (`ntLoop`, `zloop_iter`),
`memcpy` of the rest; it reaches directive `420`.

- `Z0Ok S m F u D`: the copy's start: the frame at RSP (`F`) and the stack below it for `memcpy`, the
  frame words the copy reads, `u` and `D` apart from each other and from the frame, `memcpy`'s GOT
  slot;
- `Z0Post`: `D`'s 102400 bytes are `u`'s, memory changed only there and on the stack below the frame;
  RSP and RBP kept;
- `copy0_spec`: under `memcpy`'s contract, the copy reaches `420` with `Z0Post`.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Slot

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Witness.X64.Tramp.Fc (rGotMemcpy rbOf rbOf_le rbOf_ge rbOf_mod rbOf_tail toNat_off' toNat_Fo add_add_ofNat)
open ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (load_of_wordAt wordAt_of_byteOf)
open ProverAsm.Witness.X64.Lanes (Tpl hOf hOf_lt hOf_eq hOf_mod or_eq_add mapped_shift frame8_eq
  toNat_F8 toNat_FS f8_add)

@[expose] public section

section
variable [Kraken.Labels]

/-- **Round `0`'s copy's start.** -/
structure Z0Ok (S : Nat) (m : MachineData) (F u D : BitVec 64) : Prop where
  rsp : rspOf m = F
  stack : S + 8 ≤ F.toNat
  top : F.toNat + 1248 ≤ 2 ^ 64
  frame : Mapped m.dmem (F - BitVec.ofNat 64 (S + 8)) (S + 1256)
  f8 : WordAt m.dmem (F + 8#64) 8 u.toNat
  f32 : WordAt m.dmem (F + 32#64) 8 D.toNat
  dstM : Mapped m.dmem D 102400
  dstNW : D.toNat + 102400 ≤ 2 ^ 64
  srcM : Mapped m.dmem u 102400
  srcNW : u.toNat + 102400 ≤ 2 ^ 64
  frameD : Apart (F - BitVec.ofNat 64 (S + 8)) (S + 1256) D 102400
  frameU : Apart (F - BitVec.ofNat 64 (S + 8)) (S + 1256) u 102400
  dU : Apart D 102400 u 102400
  got : GotAt m (S + 8) [(F, 1248), (D, 102400)] ["memcpy"]
  df : m.df = false

/-- What round `0`'s copy writes: the destination, the stack below the frame and the return
address. -/
def Z0W (S : Nat) (F D : BitVec 64) (p : BitVec 64) : Prop :=
  InRange D 102400 p ∨ InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) p

/-- The first walk's regions: the frame from 8 bytes below RSP, `memcpy`'s GOT slot. -/
def rRegions (F : BitVec 64) : List (BitVec 64 × Nat) := [(F - 8#64, rfSize), (gotAddr "memcpy", 8)]

/-- **After round `0`'s copy**: `D`'s 102400 bytes are `u`'s; memory changed only in `Z0W`; RSP
and RBP kept; the direction flag clear. -/
structure Z0Post (S : Nat) (m m' : MachineData) (F u D : BitVec 64) : Prop where
  rsp : rspOf m' = F
  rbp : m'.regs.get64 .rbp = m.regs.get64 .rbp
  copied : ProverAsm.Witness.X64.Tramp.Copied m.dmem m'.dmem D u 102400
  same : SameOutside m.dmem m'.dmem (Z0W S F D)
  kept : Kept m.dmem m'.dmem
  df : m'.df = false

end

end

public section

variable [Kraken.Labels]

/-- A frame word, as an environment over the frame region loads it. -/
theorem rc_load {T : Tpl} {m : MachineData} {F : BitVec 64} (h8 : 8 ≤ F.toNat)
    (vars : Nat → BitVec 64) (ret : BitVec 64) {o v : Nat}
    (hw : WordAt m.dmem (F + BitVec.ofNat 64 o) 8 v) :
    (T.env m (rRegions F) vars ret).load 0 (o + 8) 8 = BitVec.ofNat 64 v := by
  refine load_of_wordAt ?_
  show WordAt m.dmem (F - 8#64 + BitVec.ofNat 64 (o + 8)) 8 v
  rw [f8_add h8]
  exact hw

theorem rc_match_got {T : Tpl} (hal : T.aliases = [(.label rGotMemcpy, 1, 0)])
    (hkn : T.known = [⟨1, 0, 8, .label "memcpy"⟩]) {m : MachineData}
    {F : BitVec 64} (vars : Nat → BitVec 64)
    (ret : BitVec 64)
    (hbytes : ∀ i < 8, m.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      some (byteOf (Kraken.Labels.label! "memcpy").toBitVec i)) :
    (∀ p ∈ T.aliases, p.1.eval (T.env m (rRegions F) vars ret) =
      (T.env m (rRegions F) vars ret).base p.2.1 + BitVec.ofInt 64 p.2.2) ∧
    (∀ w ∈ T.known, ∀ i < w.n, m.dmem.get? ((T.env m (rRegions F) vars ret).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (T.env m (rRegions F) vars ret)) i)) := by
  refine ⟨fun p hp ↦ ?_, fun w hw i hi ↦ ?_⟩
  · rw [hal, List.mem_singleton] at hp
    subst hp
    show (Kraken.Labels.label! rGotMemcpy).toBitVec = gotAddr "memcpy" + BitVec.ofInt 64 0
    simp [gotAddr, gotLabel, rGotMemcpy]
  · rw [hkn, List.mem_singleton] at hw
    subst hw
    show m.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 (0 + i)) = _
    rw [Nat.zero_add]
    exact hbytes i hi

theorem z_wf {S : Nat} {m : MachineData} {F u D : BitVec 64} (h : Z0Ok S m F u D) {T : Tpl}
    (hT : T.ro = [1]) (vars : Nat → BitVec 64) (ret : BitVec 64) {m' : MachineData}
    (hk : Kept m.dmem m'.dmem) : (T.env m' (rRegions F) vars ret).WFRo := by
  have hs := h.stack
  have ht := h.top
  have hfs := toNat_FS hs
  have hf8 := toNat_F8 (show 8 ≤ F.toNat by omega)
  obtain ⟨-, hgnw, hgst, hgar⟩ := h.got.1 "memcpy" (List.mem_singleton_self _)
  have hgF := hgar (F, 1248) (by simp)
  simp only at hgF
  unfold NoWrap at hgnw
  unfold Apart at hgst hgF
  rw [h.rsp, hfs] at hgst
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [rRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨?_, show (F - 8#64).toNat + rfSize ≤ 2 ^ 64 by rw [hf8]; simp only [rfSize]; omega⟩
      have := mapped_shift h.frame (k := S) (n := rfSize) (by simp only [rfSize]; omega)
      rw [frame8_eq hs] at this
      exact fun i hi ↦ hk _ (this i hi)
    · exact ⟨fun i hi ↦ hk _ (h.got.mapped (List.mem_singleton_self _) i hi), hgnw⟩
  · have hr : r = 0 := by
      refine Classical.byContradiction fun h0 ↦ hro ?_
      have hlt := (List.getElem?_eq_some_iff.mp hb).1
      simp only [rRegions, List.length_cons, List.length_nil] at hlt
      show r ∈ T.ro
      rw [hT, List.mem_singleton]
      omega
    subst hr
    simp only [rRegions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases r' with _ | _ | r'
    · exact absurd rfl hne
    · simp only [rRegions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      unfold Apart
      rw [hf8, show rfSize = 1256 from rfl]
      omega
    · simp [rRegions] at hb'

/-- A byte of the frame is in no region the copy writes. -/
theorem frame_not_z0w {S : Nat} {m : MachineData} {F u D : BitVec 64} (h : Z0Ok S m F u D)
    {o i : Nat} (ho : o + 8 ≤ 1248) (hi : i < 8) :
    ¬ Z0W S F D (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hs := h.stack
  have ht := h.top
  have hfD := h.frameD
  unfold Apart at hfD
  rw [toNat_FS hs] at hfD
  have e : (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = F.toNat + o + i := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hdnw : D.toNat + 102400 ≤ 2 ^ 64 := h.dstNW
  rintro (h' | h')
  · rw [inRange_iff (by omega), e] at h'; omega
  · rw [inRange_iff (by rw [toNat_FS hs]; omega), e, toNat_FS hs] at h'; omega

/-- A byte of `u` is in no region the copy writes. -/
theorem src_not_z0w {S : Nat} {m : MachineData} {F u D : BitVec 64} (h : Z0Ok S m F u D)
    {i : Nat} (hi : i < 102400) : ¬ Z0W S F D (u + BitVec.ofNat 64 i) := by
  have hs := h.stack
  have hfU := h.frameU
  have hdu := h.dU
  have hunw : u.toNat + 102400 ≤ 2 ^ 64 := h.srcNW
  have hdnw : D.toNat + 102400 ≤ 2 ^ 64 := h.dstNW
  unfold Apart at hfU hdu
  rw [toNat_FS hs] at hfU
  have e : (u + BitVec.ofNat 64 i).toNat = u.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rintro (h' | h')
  · rw [inRange_iff (by omega), e] at h'; omega
  · rw [inRange_iff (by rw [toNat_FS hs]; omega), e, toNat_FS hs] at h'; omega

end

/-- After the first `memcpy`: RSP, the registers, the destination's first `h` bytes `u`'s, memory as
it was outside them and the stack below the frame. -/
public structure Z1Done [Kraken.Labels] (S : Nat) (m d : MachineData) (F u D : BitVec 64) : Prop where
  rsp : rspOf d = F
  r15 : d.regs.get64 .r15 = D + BitVec.ofNat 64 (hOf D.toNat)
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 (hOf D.toNat)
  r12 : d.regs.get64 .r12 = u
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (rbOf (hOf D.toNat))
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 (102400 - hOf D.toNat)
  rbp : d.regs.get64 .rbp = m.regs.get64 .rbp
  head : ∀ i < hOf D.toNat, d.dmem.get? (D + BitVec.ofNat 64 i) = m.dmem.get? (u + BitVec.ofNat 64 i)
  same : SameOutside m.dmem d.dmem (fun p ↦ InRange D (hOf D.toNat) p ∨
    InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) p)
  kept : Kept m.dmem d.dmem
  df : d.df = false

section
variable [Host] {k : Nat}

omit [Host] in
/-- The fixed bytes stay in place where memory changed only in `W0`, for a callee that writes no more. -/
public theorem dataOk_sub {rt : Runtime} {W W0 : BitVec 64 → Prop} {d d1 : DataMem} (h : rt.DataOk W0 d) (hs : SameOutside d d1 W0) (hW : ∀ p, W p → W0 p) :
    rt.DataOk W d1 := fun p b hp ↦ ⟨(hs p (h p b hp).2).trans (h p b hp).1, fun hw ↦ (h p b hp).2 (hW p hw)⟩

omit [Host] in
/-- A part of a range that starts `o` bytes above its base. -/
public theorem inRange_sub {D p : BitVec 64} {o n N : Nat} (h : InRange (D + BitVec.ofNat 64 o) n p) (ho : o + n ≤ N) (hN : N < 2 ^ 64) : InRange D N p := by
  simp only [InRange, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  have := p.isLt
  have := D.isLt
  omega

/-- **The copy to the first `memcpy`'s return.** -/
public theorem z_part1 {rt : Runtime} (hp : Placed code k) {S : Nat} (hcpy : MemcpySpec rt S)
    {m : MachineData} {F u D : BitVec 64} (h : Z0Ok S m F u D) (hF : F.toNat % 16 = 0) (hdat : rt.DataOk (Z0W S F D) m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + z1Ret) ∧
      Z1Done S m st.data F u D) ⟨m, Host.addrOf (k + z0At)⟩ := by
  let env := z1T.env m (rRegions F) (fun _ ↦ 0) (Host.addrOf (k + z1Ret)).toBitVec
  have hwf : env.WFRo := z_wf h (T := z1T) rfl _ _ (m' := m) (Kept.refl _)
  have hs := h.stack
  have ht := h.top
  have h8 : 8 ≤ F.toNat := by omega
  have hdnw : D.toNat + 102400 ≤ 2 ^ 64 := h.dstNW
  have hunw : u.toNat + 102400 ≤ 2 ^ 64 := h.srcNW
  have hfD := h.frameD
  have hfU := h.frameU
  have hdu := h.dU
  unfold Apart at hfD hfU hdu
  rw [toNat_FS hs] at hfD hfU
  have hhl := hOf_lt D.toNat
  have hm0 : Match env z1T.S m := by
    obtain ⟨ha, hkn⟩ := rc_match_got (T := z1T) rfl rfl (m := m) (F := F)
      (fun _ ↦ 0) (Host.addrOf (k + z1Ret)).toBitVec
      (fun i hi ↦ h.got.byte (List.mem_singleton_self _) hi)
    refine Tpl.match_of (by simp [RegionsOk, rRegions, z1T, rfSize]) (fun p hp ↦ ?_)
      (fun p hp ↦ by simp [z1T] at hp) (fun p hp ↦ by simp [z1T] at hp) ha hkn
      (fun p hp ↦ by simp [z1T] at hp)
    simp only [z1T, List.mem_singleton] at hp
    subst hp
    show m.regs.get64 .rsp = (F - 8#64) + BitVec.ofInt 64 8
    rw [show m.regs.get64 .rsp = rspOf m from rfl, h.rsp]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_F8 h8]
    simp only [BitVec.ofInt_ofNat, BitVec.toNat_ofNat]
    have := F.isLt
    omega
  have hD : zdS.eval env = D := by
    show env.load 0 (32 + 8) 8 = D
    rw [rc_load h8 _ _ h.f32]; simp
  have hU : zuS.eval env = u := by
    show env.load 0 (8 + 8) 8 = u
    rw [rc_load h8 _ _ h.f8]; simp
  refine walk_then hp wZ1_leaf hwf ⟨rfl, trivial⟩ rfl hm0 ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1, hret1⟩ := hl
  obtain ⟨hrdi, hrsi, hrdx, hr15, hr13, hr12, hrbx, hr14, hrsp, hrbp, hmem⟩ := wZ1_regs
  have e_rdi : st1.data.regs.get64 .rdi = D := (hm1.regs _ _ hrdi).trans hD
  have e_rsi : st1.data.regs.get64 .rsi = u := (hm1.regs _ _ hrsi).trans hU
  have e_rdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (hOf D.toNat) :=
    (hm1.regs _ _ hrdx).trans (eval_zhS hD hdnw)
  have e_rsp : rspOf st1.data = F - 8#64 := by
    rw [rspOf, hm1.regs _ _ hrsp]
    show F - 8#64 + BitVec.ofInt 64 0 = _
    simp
  -- Memory at the call: the start's outside the return address.
  have hso1 : SameOutside m.dmem st1.data.dmem (InRange (F - 8#64) 8) := by
    refine (hm1.sameOutside_ro hwf).mono fun a ⟨wr, hw, b, sz, hb, h1, h2⟩ ↦ ?_
    rw [hmem, List.mem_singleton] at hw
    subst hw
    have hb0 : env.regions[0]? = some (F - 8#64, rfSize) := rfl
    simp only at hb h1 h2
    rw [hb0] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ Option.some.inj hb
    rw [toNat_F8 h8] at h1 h2
    rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8]; omega
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept_ro hwf
  have hFS : F - BitVec.ofNat 64 (S + 8) = F - 8#64 - BitVec.ofNat 64 S := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_FS hs, BitVec.toNat_sub, toNat_F8 h8, BitVec.toNat_ofNat]
    have := F.isLt
    omega
  have ret8 : ∀ {p}, InRange (F - 8#64) 8 p → InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) p := fun {p} hp ↦ by
    rw [hFS]
    exact inRange_sub (o := S) (n := 8) (by rwa [BitVec.sub_add_cancel]) (Nat.le_refl _) (by omega)
  have hpre : MemcpyPre st1.data ∧ StackOk st1.data S ∧ DataRule rt (CopyMem S st1.data) st1.data := by
    refine ⟨⟨⟨by omega, by rw [e_rsp, toNat_F8 h8]; omega, fun i hi ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨by rw [e_rsp, toNat_F8 h8]; omega, by rw [e_rsp, toNat_F8 h8]; omega, fun i hi ↦ ?_⟩,
      DataRule.of_data (.of (by rw [e_rsp, toNat_F8 h8]; omega) (hm1.df.trans h.df))
        (dataOk_sub hdat (hso1.mono fun p hp ↦ .inr (ret8 hp)) fun p hp ↦ hp.elim (fun hp ↦ .inl ?_) fun hp ↦ .inr (by
          rw [hFS]; unfold scratchRet at hp; rwa [e_rsp] at hp))⟩
    · rw [e_rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      have := h.frame (S + i) (by omega)
      rw [hFS, show F - 8#64 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) =
        F - 8#64 + BitVec.ofNat 64 i by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
      exact hk1 _ this
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, BitVec.toNat_ofNat]
      exact fun i hi ↦ hk1 _ (h.dstM i (by omega))
    · simp only [NativeRustcX64.reg, e_rsi, e_rdx, BitVec.toNat_ofNat]
      exact fun i hi ↦ hk1 _ (h.srcM i (by omega))
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, BitVec.toNat_ofNat, NoWrap]; omega
    · simp only [NativeRustcX64.reg, e_rsi, e_rdx, BitVec.toNat_ofNat, NoWrap]; omega
    · simp only [NativeRustcX64.reg, e_rdi, e_rsi, e_rdx, BitVec.toNat_ofNat, Apart]; omega
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, e_rsp, BitVec.toNat_ofNat, Apart, toNat_F8 h8]
      omega
    · rw [e_rsp, ← hFS]
      exact hk1 _ (h.frame i (by omega))
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, BitVec.toNat_ofNat] at hp
      exact inRange_sub (o := 0) (by rw [BitVec.add_zero]; exact hp) (by omega) (by decide)
  refine (Spec.apply hcpy hpc1 hpre).mono fun st2 ⟨hpc2, hrsp2, ⟨⟨d, hpost, hsc⟩, hk2⟩, hdf2⟩ ↦ ?_
  obtain ⟨-, hby, hsd, hsv, -⟩ := hpost
  simp only [NativeRustcX64.reg, e_rdi, e_rsi, e_rdx, BitVec.toNat_ofNat] at hby hsd
  rw [Nat.mod_eq_of_lt (by omega)] at hby hsd
  have hsc' : SameOutside d st2.data.dmem (InRange (F - BitVec.ofNat 64 (S + 8)) S) := by
    rw [hFS, ← e_rsp]; exact hsc
  have hso2 : SameOutside st1.data.dmem st2.data.dmem (fun p ↦ InRange D (hOf D.toNat) p ∨
      InRange (F - BitVec.ofNat 64 (S + 8)) S p) :=
    (hsd.trans hsc').mono fun _ h ↦ h
  have hr1 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r := hsv
  refine ⟨hpc2.trans hret1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi ↦ ?_, ?_,
    fun p hp ↦ hk2 _ (hk1 _ hp), hdf2⟩
  · rw [hrsp2, e_rsp]; exact BitVec.sub_add_cancel F 8#64
  · rw [hr1 .r15 rfl, hm1.regs _ _ hr15, eval_zaS hD hdnw]
  · rw [hr1 .r13 rfl, hm1.regs _ _ hr13, eval_zhS hD hdnw]
  · rw [hr1 .r12 rfl, hm1.regs _ _ hr12]; exact hU
  · rw [hr1 .rbx rfl, hm1.regs _ _ hrbx, eval_zbS hD hdnw]
  · rw [hr1 .r14 rfl, hm1.regs _ _ hr14, eval_ztS hD hdnw]
  · rw [hr1 .rbp rfl, hm1.regs _ _ hrbp]; rfl
  · -- The destination's first bytes.
    have hDi : (D + BitVec.ofNat 64 i).toNat = D.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hsc' _ fun hin ↦ by
      rw [inRange_iff (by rw [toNat_FS hs]; omega), hDi, toNat_FS hs] at hin; omega]
    rw [hby i (by simp [NativeRustcX64.bytesOf]; omega)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    have hUi : (u + BitVec.ofNat 64 i).toNat = u.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hn1 : ¬ InRange (F - 8#64) 8 (u + BitVec.ofNat 64 i) := fun h' ↦ by
      rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8, hUi] at h'; omega
    have hmap := hk1 _ (h.srcM i (by omega))
    rw [hso1 _ hn1] at hmap ⊢
    revert hmap
    cases m.dmem.get? (u + BitVec.ofNat 64 i) <;> simp
  · intro p hp
    have a1 : ¬ (InRange D (hOf D.toNat) p ∨ InRange (F - BitVec.ofNat 64 (S + 8)) S p) := by
      rintro (h' | h')
      · exact hp (.inl h')
      · refine hp (.inr ?_)
        rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs] at h' ⊢; omega
    have a2 : ¬ InRange (F - 8#64) 8 p := fun h' ↦ by
      refine hp (.inr ?_)
      rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8] at h'
      rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs]; omega
    rw [hso2 p a1, hso1 p a2]

end

/-- After the loop: RSP, the registers the tail reads, the destination's first `h + rbOf h` bytes
`u`'s, memory as it was outside `Z0W`. -/
public structure Z2Done [Kraken.Labels] (S : Nat) (m d : MachineData) (F u D : BitVec 64) : Prop where
  rsp : rspOf d = F
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 (hOf D.toNat)
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (rbOf (hOf D.toNat))
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 (102400 - hOf D.toNat)
  rbp : d.regs.get64 .rbp = m.regs.get64 .rbp
  head : ∀ i < hOf D.toNat + rbOf (hOf D.toNat), d.dmem.get? (D + BitVec.ofNat 64 i) =
    m.dmem.get? (u + BitVec.ofNat 64 i)
  same : SameOutside m.dmem d.dmem (Z0W S F D)
  kept : Kept m.dmem d.dmem
  df : d.df = false

section
variable [Kraken.Labels]

/-- The second walk's ghosts: R15 `A`, R12 `h`, R13 `u`. -/
@[expose] public def zVars2 (A : BitVec 64) (hh : Nat) (u : BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 70 then A else if j = 73 then BitVec.ofNat 64 hh else if j = 74 then u else 0

/-- The third walk's ghosts: R14 the bound, R12 `h`, RBX `102400 - h`. -/
@[expose] public def zVars3 (hh B : Nat) (j : Nat) : BitVec 64 :=
  if j = 61 then BitVec.ofNat 64 B else if j = 73 then BitVec.ofNat 64 hh
  else if j = 75 then BitVec.ofNat 64 (102400 - hh) else 0

end

section
variable [Host] {k : Nat}

/-- **From the first `memcpy`'s return to the loop's exit.** -/
public theorem z_part2 (hp : Placed code k) {S : Nat} {m d : MachineData} {F u D : BitVec 64}
    (h : Z0Ok S m F u D) (h1 : Z1Done S m d F u D) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + zlOut) ∧
      Z2Done S m st.data F u D) ⟨d, Host.addrOf (k + z1Ret)⟩ := by
  have hdnw : D.toNat + 102400 ≤ 2 ^ 64 := h.dstNW
  have hunw : u.toNat + 102400 ≤ 2 ^ 64 := h.srcNW
  have hdu := h.dU
  unfold Apart at hdu
  have hhl := hOf_lt D.toNat
  have hBl := rbOf_le (hOf D.toNat)
  have hBg := rbOf_ge hhl
  have hBm := rbOf_mod (hOf D.toNat)
  let A := D + BitVec.ofNat 64 (hOf D.toNat)
  let Sv := u + BitVec.ofNat 64 (hOf D.toNat)
  let env := z2T.env d [] (zVars2 A (hOf D.toNat) u) 0
  have hwf : env.WFRo :=
    Tpl.wf_of (fun e he ↦ by simp at he) (fun r r' b b' n n' _ _ hb ↦ by simp at hb)
  have hm2 : Match env z2T.S d := by
    refine Tpl.match_of (by simp [RegionsOk, z2T]) (fun p hp ↦ ?_) (fun p hp ↦ by
      simp [z2T] at hp) (fun p hp ↦ by simp [z2T] at hp) (fun p hp ↦ by simp [z2T] at hp)
      (fun wr hw ↦ by simp [z2T] at hw) (fun p hp ↦ by simp [z2T] at hp)
    simp only [z2T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h1.r15
    · exact h1.r13
    · exact h1.r12
  refine walk_then hp wZ2_leaf hwf ⟨trivial, trivial⟩ rfl hm2 ⟨fun st3 hl ↦ ?_, trivial⟩
  obtain ⟨hm3, -, hpc3⟩ := hl
  obtain ⟨hrax, hrcx, hmem⟩ := wZ2_regs
  have hd3 : st3.data.dmem = d.dmem := hm3.dmem_eq_ro hwf hmem
  obtain ⟨kr15, kr13, kkeep⟩ := wZ2_keep
  have hreg3' : ∀ r ∈ [Reg64.rsp, .rbp, .rbx, .r14], st3.data.regs.get64 r = d.regs.get64 r :=
    fun r hr ↦ hm3.regs _ _ (kkeep r hr)
  have hAn : A.toNat = D.toNat + (hOf D.toNat) := by
    show (D + BitVec.ofNat 64 (hOf D.toNat)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hSn : Sv.toNat = u.toNat + (hOf D.toNat) := by
    show (u + BitVec.ofNat 64 (hOf D.toNat)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hloop : ZLoopOk st3.data A Sv (rbOf (hOf D.toNat)) 0 := by
    refine ⟨hm3.regs _ _ kr15, ?_, ?_, hm3.regs _ _ hrcx, by omega, hBm, rfl, by omega,
      by rw [hAn]; exact hOf_mod _, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, ?_, ?_⟩
    · rw [hm3.regs _ _ hrax]
      show 32#64 + (u + BitVec.ofNat 64 (hOf D.toNat)) = u + BitVec.ofNat 64 (hOf D.toNat) + 32#64
      exact BitVec.add_comm _ _
    · rw [hreg3' .rbx (by simp)]; exact h1.rbx
    · rw [hd3, BitVec.add_zero]
      show (d.dmem.get? (D + BitVec.ofNat 64 (hOf D.toNat) + BitVec.ofNat 64 i)).isSome
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h1.kept _ (h.dstM _ (by omega))
    · rw [BitVec.add_zero, hAn]; omega
    · rw [hd3, BitVec.add_zero]
      show (d.dmem.get? (u + BitVec.ofNat 64 (hOf D.toNat) + BitVec.ofNat 64 i)).isSome
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h1.kept _ (h.srcM _ (by omega))
    · rw [BitVec.add_zero, hSn]; omega
    · unfold Apart
      rw [BitVec.add_zero, BitVec.add_zero, hAn, hSn]
      omega
  obtain ⟨d3, pc3⟩ := st3
  simp only [Stop.Ok] at hpc3
  subst hpc3
  have hnt := ProverAsm.Witness.X64.Tramp.ntLoop (head := Host.addrOf (k + zlAt))
    (out := Host.addrOf (k + zlOut)) (A := A) (Sv := Sv) (B := rbOf (hOf D.toNat))
    (fun c m ↦ ZLoopOk m A Sv (rbOf (hOf D.toNat)) c)
    (fun a b ↦ (∀ r, r ≠ .rcx → r ≠ .rdx → b.regs.get64 r = a.regs.get64 r) ∧ b.df = a.df)
    (fun {_ _ _} ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨fun r (ha : r ≠ .rcx) (hc : r ≠ .rdx) ↦
      (h3 r ha hc).trans (h1 r ha hc), h4.trans h2⟩)
    (by unfold NoWrap; rw [hAn]; omega) (by unfold NoWrap; rw [hSn]; omega)
    (by unfold Apart; rw [hAn, hSn]; omega)
    (fun c m _ hc ↦ zloop_iter hp c m hc) ((rbOf (hOf D.toNat)) / 64 - 1) (c := 0) (by omega) hloop
  refine hnt.mono fun st4 ⟨hpc4, hby4, hso4, hk4, hr4, hdf4⟩ ↦ ?_
  simp only [Nat.sub_zero, BitVec.add_zero] at hby4 hso4
  simp only at hd3 hm3 hreg3'
  have hInA : ∀ p, InRange A (rbOf (hOf D.toNat)) p → InRange D 102400 p := by
    intro p hp'
    rw [inRange_iff (by rw [hAn]; omega), hAn] at hp'
    rw [inRange_iff (by omega)]; omega
  have hsame1 : SameOutside m.dmem d.dmem (Z0W S F D) := h1.same.mono fun p hp' ↦ by
    rcases hp' with h' | h'
    · left
      rw [inRange_iff (by omega)] at h' ⊢; omega
    · exact .inr h'
  have hreg4 : ∀ r ∈ [Reg64.rsp, .rbp, .rbx, .r14], st4.data.regs.get64 r = d.regs.get64 r :=
    fun r hr ↦ by
      rw [hr4 r (by revert hr; decide +revert) (by revert hr; decide +revert)]
      exact hreg3' r hr
  refine ⟨hpc4, ?_, ?_, ?_, ?_, ?_, fun i hi ↦ ?_, fun p hp' ↦ ?_,
    fun p hp' ↦ hk4 _ (by rw [hd3]; exact h1.kept _ hp'), hdf4.trans (hm3.df.trans h1.df)⟩
  · rw [rspOf, hreg4 .rsp (by simp)]; exact h1.rsp
  · rw [hr4 .r13 (by decide) (by decide), hm3.regs _ _ kr13]; rfl
  · rw [hreg4 .rbx (by simp)]; exact h1.rbx
  · rw [hreg4 .r14 (by simp)]; exact h1.r14
  · rw [hreg4 .rbp (by simp)]; exact h1.rbp
  · by_cases hih : i < (hOf D.toNat)
    · rw [hso4 _ fun hin ↦ ?_, hd3]
      · exact h1.head i hih
      · rw [inRange_iff (by rw [hAn]; omega), hAn, BitVec.toNat_add, BitVec.toNat_ofNat] at hin
        omega
    · have := hby4 (i - (hOf D.toNat)) (by omega)
      have e1 : A + BitVec.ofNat 64 (i - (hOf D.toNat)) = D + BitVec.ofNat 64 i := by
        show D + BitVec.ofNat 64 (hOf D.toNat) + BitVec.ofNat 64 (i - (hOf D.toNat)) = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add,
          show (hOf D.toNat) + (i - (hOf D.toNat)) = i by omega]
      have e2 : Sv + BitVec.ofNat 64 (i - (hOf D.toNat)) = u + BitVec.ofNat 64 i := by
        show u + BitVec.ofNat 64 (hOf D.toNat) + BitVec.ofNat 64 (i - (hOf D.toNat)) = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add,
          show (hOf D.toNat) + (i - (hOf D.toNat)) = i by omega]
      rw [e1, e2, hd3] at this
      rw [this]
      exact (hsame1 _ (src_not_z0w h (by omega)))
  · rw [hso4 p fun hin ↦ hp' (.inl (hInA _ hin)), hd3]
    exact hsame1 p hp'

/-- **From the loop's exit to the second `memcpy`'s return.** -/
public theorem z_part3 {rt : Runtime} (hp : Placed code k) {S : Nat} (hcpy : MemcpySpec rt S) {m d : MachineData}
    {F u D : BitVec 64} (h : Z0Ok S m F u D) (h2 : Z2Done S m d F u D) (hF : F.toNat % 16 = 0) (hdat : rt.DataOk (Z0W S F D) m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + z2Ret) ∧
      Z0Post S m st.data F u D) ⟨d, Host.addrOf (k + zlOut)⟩ := by
  have hs := h.stack
  have ht := h.top
  have h8 : 8 ≤ F.toNat := by omega
  have hdnw : D.toNat + 102400 ≤ 2 ^ 64 := h.dstNW
  have hunw : u.toNat + 102400 ≤ 2 ^ 64 := h.srcNW
  have hfD := h.frameD
  have hfU := h.frameU
  have hdu := h.dU
  unfold Apart at hfD hfU hdu
  rw [toNat_FS hs] at hfD hfU
  have hhl := hOf_lt D.toNat
  have hBl := rbOf_le (hOf D.toNat)
  have hBg := rbOf_ge hhl
  have hBm := rbOf_mod (hOf D.toNat)
  have htl := rbOf_tail hhl
  let env := z3T.env d (rRegions F) (zVars3 (hOf D.toNat) (rbOf (hOf D.toNat)))
    (Host.addrOf (k + z2Ret)).toBitVec
  have hwf : env.WFRo := z_wf h (T := z3T) rfl _ _ (m' := d) h2.kept
  -- `memcpy`'s GOT slot, which the copy does not write.
  have hgot : ∀ i < 8, d.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      some (byteOf (Kraken.Labels.label! "memcpy").toBitVec i) := by
    intro i hi
    rw [h2.same _ ?_, h.got.byte (List.mem_singleton_self _) hi]
    obtain ⟨-, hgnw, hgst, hgar⟩ := h.got.1 "memcpy" (List.mem_singleton_self _)
    have hgD := hgar (D, 102400) (by simp)
    simp only at hgD
    unfold NoWrap at hgnw
    unfold Apart at hgst hgD
    rw [h.rsp, toNat_FS hs] at hgst
    have e : (gotAddr "memcpy" + BitVec.ofNat 64 i).toNat = (gotAddr "memcpy").toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rintro (h' | h')
    · rw [inRange_iff (by omega), e] at h'; omega
    · rw [inRange_iff (by rw [toNat_FS hs]; omega), e, toNat_FS hs] at h'; omega
  -- The frame words the walk reads, as at the start.
  have hfw : ∀ {o v}, o + 8 ≤ 1248 → WordAt m.dmem (F + BitVec.ofNat 64 o) 8 v →
      WordAt d.dmem (F + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    hw.of_agree fun i hi ↦ h2.same _ (frame_not_z0w h ho hi)
  have hm3 : Match env z3T.S d := by
    obtain ⟨ha, hkn⟩ := rc_match_got (T := z3T) rfl rfl (m := d) (F := F) _ _ hgot
    refine Tpl.match_of (by simp [RegionsOk, rRegions, z3T, rfSize]) (fun p hp ↦ ?_)
      (fun p hp ↦ by simp [z3T] at hp) (fun p hp ↦ by simp [z3T] at hp) ha hkn
      (fun p hp ↦ by simp [z3T] at hp)
    simp only [z3T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show d.regs.get64 .rsp = (F - 8#64) + BitVec.ofInt 64 8
      rw [show d.regs.get64 .rsp = rspOf d from rfl, h2.rsp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, toNat_F8 h8]
      simp only [BitVec.ofInt_ofNat, BitVec.toNat_ofNat]
      have := F.isLt
      omega
    · exact h2.rbx
    · exact h2.r13
    · exact h2.r14
  have hoS : zoS.eval env = BitVec.ofNat 64 (rbOf (hOf D.toNat) + hOf D.toNat) := by
    show BinOp.apply .or .W64 (BitVec.ofNat 64 (rbOf (hOf D.toNat))) (BitVec.ofNat 64 (hOf D.toNat)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show rbOf (hOf D.toNat) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show hOf D.toNat < 2 ^ 64 by omega), or_eq_add hBm hhl]
    simp only [Width.bits]
    omega
  have l16 : env.load 0 16 8 = u := by
    show env.load 0 (8 + 8) 8 = u
    rw [rc_load h8 _ _ (hfw (by decide) h.f8)]; simp
  have l40 : env.load 0 40 8 = D := by
    show env.load 0 (32 + 8) 8 = D
    rw [rc_load h8 _ _ (hfw (by decide) h.f32)]; simp
  refine walk_then hp wZ3_leaf hwf ⟨rfl, trivial⟩ rfl hm3 ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1, hret1⟩ := hl
  obtain ⟨hrdi, hrsi, hrdx, hrsp, hrbp, hmem⟩ := wZ3_regs
  let o := rbOf (hOf D.toNat) + hOf D.toNat
  let tl := 102400 - hOf D.toNat - rbOf (hOf D.toNat)
  have e_rdi : st1.data.regs.get64 .rdi = D + BitVec.ofNat 64 o := by
    rw [hm1.regs _ _ hrdi]
    show env.load 0 40 8 + zoS.eval env = _
    rw [hoS, l40]
  have e_rsi : st1.data.regs.get64 .rsi = u + BitVec.ofNat 64 o := by
    rw [hm1.regs _ _ hrsi]
    show env.load 0 16 8 + zoS.eval env = _
    rw [hoS, l16]
  have e_rdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 tl := by
    rw [hm1.regs _ _ hrdx]
    show BinOp.apply .and .W32 (BitVec.ofNat 64 (102400 - hOf D.toNat)) (BitVec.ofNat 64 63) = _
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, Sym.ext, Sym.low, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat, Width.bits]
    rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have e_rsp : rspOf st1.data = F - 8#64 := by
    rw [rspOf, hm1.regs _ _ hrsp]
    show F - 8#64 + BitVec.ofInt 64 0 = _
    simp
  have hso1 : SameOutside d.dmem st1.data.dmem (InRange (F - 8#64) 8) := by
    refine (hm1.sameOutside_ro hwf).mono fun a ⟨wr, hw, b, sz, hb, h1, h2'⟩ ↦ ?_
    rw [hmem, List.mem_singleton] at hw
    subst hw
    have hb0 : env.regions[0]? = some (F - 8#64, rfSize) := rfl
    simp only at hb h1 h2'
    rw [hb0] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ Option.some.inj hb
    rw [toNat_F8 h8] at h1 h2'
    rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8]; omega
  have hk1 : Kept d.dmem st1.data.dmem := hm1.kept_ro hwf
  have hkm : Kept m.dmem st1.data.dmem := fun p hp ↦ hk1 _ (h2.kept _ hp)
  have hFS : F - BitVec.ofNat 64 (S + 8) = F - 8#64 - BitVec.ofNat 64 S := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_FS hs, BitVec.toNat_sub, toNat_F8 h8, BitVec.toNat_ofNat]
    have := F.isLt
    omega
  have hDo : ∀ i, i < 102400 → (D + BitVec.ofNat 64 i).toNat = D.toNat + i := fun i hi ↦
    toNat_off' (n := 102400) (by omega) (by omega)
  have hUo : ∀ i, i < 102400 → (u + BitVec.ofNat 64 i).toNat = u.toNat + i := fun i hi ↦
    toNat_off' (n := 102400) (by omega) (by omega)
  -- The tail's offset: inside the block, or the block's end with an empty tail, where the
  -- address may wrap to `0`.
  have hDo' : (D + BitVec.ofNat 64 o).toNat = D.toNat + o ∨
      (tl = 0 ∧ (D + BitVec.ofNat 64 o).toNat = 0) := by
    by_cases h' : o < 102400
    · exact .inl (hDo o h')
    · refine if hc : D.toNat + o < 2 ^ 64 then .inl ?_ else .inr ⟨by omega, ?_⟩
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hUo' : (u + BitVec.ofNat 64 o).toNat = u.toNat + o ∨
      (tl = 0 ∧ (u + BitVec.ofNat 64 o).toNat = 0) := by
    by_cases h' : o < 102400
    · exact .inl (hUo o h')
    · refine if hc : u.toNat + o < 2 ^ 64 then .inl ?_ else .inr ⟨by omega, ?_⟩
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ho : o + tl = 102400 := by omega
  have ret8 : ∀ {p}, InRange (F - 8#64) 8 p → InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) p := fun {p} hp ↦ by
    rw [hFS]
    exact inRange_sub (o := S) (n := 8) (by rwa [BitVec.sub_add_cancel]) (Nat.le_refl _) (by omega)
  have hpre : MemcpyPre st1.data ∧ StackOk st1.data S ∧ DataRule rt (CopyMem S st1.data) st1.data := by
    refine ⟨⟨⟨by omega, by rw [e_rsp, toNat_F8 h8]; omega, fun i hi ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨by rw [e_rsp, toNat_F8 h8]; omega, by rw [e_rsp, toNat_F8 h8]; omega, fun i hi ↦ ?_⟩,
      DataRule.of_data (.of (by rw [e_rsp, toNat_F8 h8]; omega) (hm1.df.trans h2.df))
        (dataOk_sub hdat (fun p hp ↦ (hso1 p fun h' ↦ hp (.inr (ret8 h'))).trans (h2.same p hp)) fun p hp ↦ hp.elim (fun hp ↦ .inl ?_) fun hp ↦ .inr (by
          rw [hFS]; unfold scratchRet at hp; rwa [e_rsp] at hp))⟩
    · rw [e_rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      have := h.frame (S + i) (by omega)
      rw [hFS, show F - 8#64 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) =
        F - 8#64 + BitVec.ofNat 64 i by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
      exact hkm _ this
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, BitVec.toNat_ofNat]
      intro i hi
      rw [add_add_ofNat]
      exact hkm _ (h.dstM _ (by omega))
    · simp only [NativeRustcX64.reg, e_rsi, e_rdx, BitVec.toNat_ofNat]
      intro i hi
      rw [add_add_ofNat]
      exact hkm _ (h.srcM _ (by omega))
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, BitVec.toNat_ofNat, NoWrap]
      rcases hDo' with e | ⟨e1, e⟩ <;> rw [e] <;> omega
    · simp only [NativeRustcX64.reg, e_rsi, e_rdx, BitVec.toNat_ofNat, NoWrap]
      rcases hUo' with e | ⟨e1, e⟩ <;> rw [e] <;> omega
    · simp only [NativeRustcX64.reg, e_rdi, e_rsi, e_rdx, BitVec.toNat_ofNat, Apart]
      rcases hDo' with e | ⟨e1, e⟩ <;> rcases hUo' with e' | ⟨e1', e'⟩ <;> rw [e, e'] <;> omega
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, e_rsp, BitVec.toNat_ofNat, Apart, toNat_F8 h8]
      rcases hDo' with e | ⟨e1, e⟩ <;> rw [e] <;> omega
    · rw [e_rsp, ← hFS]
      exact hkm _ (h.frame i (by omega))
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, BitVec.toNat_ofNat] at hp
      exact inRange_sub (o := o) hp (by omega) (by decide)
  refine (Spec.apply hcpy hpc1 hpre).mono fun st2 ⟨hpc2, hrsp2, ⟨⟨d', hpost, hsc⟩, hk2⟩, hdf2⟩ ↦ ?_
  obtain ⟨-, hby, hsd, hsv, -⟩ := hpost
  simp only [NativeRustcX64.reg, e_rdi, e_rsi, e_rdx, BitVec.toNat_ofNat] at hby hsd
  rw [Nat.mod_eq_of_lt (show tl < 2 ^ 64 by omega)] at hby hsd
  have hsc' : SameOutside d' st2.data.dmem (InRange (F - BitVec.ofNat 64 (S + 8)) S) := by
    rw [hFS, ← e_rsp]; exact hsc
  have hso2 : SameOutside st1.data.dmem st2.data.dmem (fun p ↦ InRange (D + BitVec.ofNat 64 o) tl p ∨
      InRange (F - BitVec.ofNat 64 (S + 8)) S p) :=
    (hsd.trans hsc').mono fun _ h ↦ h
  have hr1 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r := hsv
  -- A byte of the destination below `o` is in neither write of the call.
  have hnD : ∀ i < o, ¬ (InRange (D + BitVec.ofNat 64 o) tl (D + BitVec.ofNat 64 i) ∨
      InRange (F - BitVec.ofNat 64 (S + 8)) S (D + BitVec.ofNat 64 i)) := by
    intro i hi hin
    rcases hin with hin | hin
    · rcases hDo' with e | ⟨e1, -⟩
      · rw [inRange_iff (by rw [e]; omega), e, hDo i (by omega)] at hin
        omega
      · rw [e1] at hin; exact absurd hin (by unfold InRange; omega)
    · rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs, hDo i (by omega)] at hin
      omega
  have hnF8 : ∀ p, ¬ Z0W S F D p → ¬ InRange (F - 8#64) 8 p := by
    intro p hp hin
    refine hp (.inr ?_)
    rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8] at hin
    rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs]; omega
  refine ⟨hpc2.trans hret1, ⟨?_, ?_, fun i hi ↦ ?_, fun p hp' ↦ ?_,
    fun p hp' ↦ hk2 _ (hkm _ hp'), hdf2⟩⟩
  · rw [hrsp2, e_rsp]; exact BitVec.sub_add_cancel F 8#64
  · rw [hr1 .rbp rfl, hm1.regs _ _ hrbp]; exact h2.rbp
  · by_cases hio : i < o
    · rw [hso2 _ (hnD i hio), hso1 _ fun hin ↦ by
        rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8, hDo i (by omega)] at hin; omega]
      exact h2.head i (by omega)
    · have hi' : i - o < tl := by omega
      have eD : D + BitVec.ofNat 64 i = D + BitVec.ofNat 64 o + BitVec.ofNat 64 (i - o) := by
        rw [add_add_ofNat, show o + (i - o) = i by omega]
      have eU : u + BitVec.ofNat 64 o + BitVec.ofNat 64 (i - o) = u + BitVec.ofNat 64 i := by
        rw [add_add_ofNat, show o + (i - o) = i by omega]
      rw [eD, hsc' _ fun hin ↦ ?_]
      · rw [hby (i - o) (by simp [NativeRustcX64.bytesOf]; omega)]
        simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
        rw [eU]
        have hnu := src_not_z0w h hi
        have hmap := hkm _ (h.srcM i hi)
        rw [hso1 _ (hnF8 _ hnu), h2.same _ hnu] at hmap ⊢
        revert hmap
        cases m.dmem.get? (u + BitVec.ofNat 64 i) <;> simp
      · rw [← eD, inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs, hDo i (by omega)] at hin
        omega
  · have hnot : ¬ (InRange (D + BitVec.ofNat 64 o) tl p ∨
        InRange (F - BitVec.ofNat 64 (S + 8)) S p) := by
      rintro (hin | hin)
      · refine hp' (.inl ?_)
        rcases hDo' with e | ⟨e1, -⟩
        · rw [inRange_iff (by rw [e]; omega), e] at hin
          rw [inRange_iff (by omega)]; omega
        · rw [e1] at hin; exact absurd hin (by unfold InRange; omega)
      · refine hp' (.inr ?_)
        rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs] at hin ⊢; omega
    rw [hso2 p hnot, hso1 p (hnF8 p hp'), h2.same p hp']

/-- **Round `0`'s stream copy**: from `382`, under `memcpy`'s contract, the machine reaches `420`
with the slot's round `0` at `D` holding `u`'s 102400 bytes (`Z0Post`). -/
public theorem copy0_spec {rt : Runtime} (hp : Placed code k) {S : Nat} (hcpy : MemcpySpec rt S) {m : MachineData}
    {F u D : BitVec 64} (h : Z0Ok S m F u D) (hF : F.toNat % 16 = 0) (hdat : rt.DataOk (Z0W S F D) m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + z2Ret) ∧
      Z0Post S m st.data F u D) ⟨m, Host.addrOf (k + z0At)⟩ :=
  (z_part1 hp hcpy h hF hdat).bind fun st1 ⟨hpc1, h1⟩ ↦ by
    obtain ⟨d1, pc1⟩ := st1
    simp only at hpc1
    subst hpc1
    exact (z_part2 hp h h1).bind fun st2 ⟨hpc2, h2⟩ ↦ by
      obtain ⟨d2, pc2⟩ := st2
      simp only at hpc2
      subst hpc2
      exact z_part3 hp hcpy h h2 hF hdat

end

end ProverAsm.Witness.X64.BlockLanes.Slot
