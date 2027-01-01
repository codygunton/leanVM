module

public import ProverAsm.Witness.X64.BlockLanes.Slot.RoundWalks
public import ProverAsm.Witness.X64.BlockLanes.Slot.Copy0
public import ProverAsm.Runtime.X64.CallRule

/-!
# A round's copy into the slot

After `linear`, a round of `block_lanes_into` with a slot copies `u`'s 102400 bytes into the slot's
round `r`, at `D = base + 8·stride·r`, from directive `468` to directive `509`.

- `RcOk S m F u base D stride r`: the copy's start: the frame at RSP (`F`) and the stack below it for
  `memcpy`, R14 the round, the frame words the copy reads (`16` `u`, `32` `base`, `48` `stride`,
  `128` `D + 63`, `160` `u - D`), `u` and `D` apart from each other and from the frame, `memcpy`'s GOT
  slot;
- `RcPost`: `D`'s 102400 bytes are `u`'s, memory changed only there, on the stack below the frame and
  in the frame's words `80` to `104`; RSP, RBP, R14 and R15 kept;
- `roundCopy_spec`: under `memcpy`'s contract, the copy reaches `509` with `RcPost`.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Slot

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Witness.X64.Tramp.Fc (rbOf rbOf_le rbOf_ge rbOf_mod rbOf_tail toNat_off' toNat_Fo add_add_ofNat)
open ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (load_of_wordAt wordAt_of_byteOf)
open ProverAsm.Witness.X64.Lanes (Tpl hOf hOf_lt hOf_eq hOf_mod or_eq_add mapped_shift frame8_eq
  toNat_F8 toNat_FS f8_add)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The round copy's start.** -/
structure RcOk (S : Nat) (m : MachineData) (F u base D : BitVec 64) (stride r : Nat) : Prop where
  rsp : rspOf m = F
  stack : S + 8 ≤ F.toNat
  top : F.toNat + 1248 ≤ 2 ^ 64
  frame : Mapped m.dmem (F - BitVec.ofNat 64 (S + 8)) (S + 1256)
  r14 : m.regs.get64 .r14 = BitVec.ofNat 64 r
  f16 : WordAt m.dmem (F + 16#64) 8 u.toNat
  f32 : WordAt m.dmem (F + 32#64) 8 base.toNat
  f48 : WordAt m.dmem (F + 48#64) 8 stride
  f128 : WordAt m.dmem (F + 128#64) 8 (D + 63#64).toNat
  f160 : WordAt m.dmem (F + 160#64) 8 (u - D).toNat
  hD : D = base + BitVec.ofNat 64 r * BitVec.ofNat 64 stride * 8#64
  dstM : Mapped m.dmem D 102400
  dstNW : D.toNat + 102400 ≤ 2 ^ 64
  srcM : Mapped m.dmem u 102400
  srcNW : u.toNat + 102400 ≤ 2 ^ 64
  frameD : Apart (F - BitVec.ofNat 64 (S + 8)) (S + 1256) D 102400
  frameU : Apart (F - BitVec.ofNat 64 (S + 8)) (S + 1256) u 102400
  dU : Apart D 102400 u 102400
  got : GotAt m (S + 8) [(F, 1248), (D, 102400)] ["memcpy"]
  df : m.df = false

/-- What the round copy writes: the destination, the stack below the frame and the return address,
and the frame's words `80` to `104`. -/
def RcW (S : Nat) (F D : BitVec 64) (p : BitVec 64) : Prop :=
  InRange D 102400 p ∨ InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) p ∨ InRange (F + 80#64) 24 p

/-- **After the round copy**: `D`'s 102400 bytes are `u`'s; memory changed only in `RcW`; RSP,
RBP, R14 and R15 kept; the direction flag clear. -/
structure RcPost (S : Nat) (m m' : MachineData) (F u D : BitVec 64) : Prop where
  rsp : rspOf m' = F
  rbp : m'.regs.get64 .rbp = m.regs.get64 .rbp
  r14 : m'.regs.get64 .r14 = m.regs.get64 .r14
  r15 : m'.regs.get64 .r15 = m.regs.get64 .r15
  copied : ProverAsm.Witness.X64.Tramp.Copied m.dmem m'.dmem D u 102400
  same : SameOutside m.dmem m'.dmem (RcW S F D)
  kept : Kept m.dmem m'.dmem
  df : m'.df = false

end

end

public section

variable [Kraken.Labels]

theorem rc_wf {S : Nat} {m : MachineData} {F u base D : BitVec 64} {stride r : Nat}
    (h : RcOk S m F u base D stride r) {T : Tpl} (hT : T.ro = [1]) (vars : Nat → BitVec 64)
    (ret : BitVec 64) {m' : MachineData} (hk : Kept m.dmem m'.dmem) :
    (T.env m' (rRegions F) vars ret).WFRo := by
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

end

/-- After the first `memcpy`: RSP, the registers, the frame words the walk wrote, the destination's
first `h` bytes `u`'s, memory as it was outside them and the stack below the frame. -/
public structure Rc1Done [Kraken.Labels] (S : Nat) (m d : MachineData) (F u D : BitVec 64) : Prop where
  rsp : rspOf d = F
  r13 : d.regs.get64 .r13 = D + BitVec.ofNat 64 (hOf D.toNat)
  rbx : d.regs.get64 .rbx = u + BitVec.ofNat 64 (hOf D.toNat)
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (rbOf (hOf D.toNat))
  rbp : d.regs.get64 .rbp = m.regs.get64 .rbp
  r14 : d.regs.get64 .r14 = m.regs.get64 .r14
  r15 : d.regs.get64 .r15 = m.regs.get64 .r15
  f96 : WordAt d.dmem (F + 96#64) 8 D.toNat
  f88 : WordAt d.dmem (F + 88#64) 8 (102400 - hOf D.toNat)
  f80 : WordAt d.dmem (F + 80#64) 8 (hOf D.toNat)
  head : ∀ i < hOf D.toNat, d.dmem.get? (D + BitVec.ofNat 64 i) = m.dmem.get? (u + BitVec.ofNat 64 i)
  same : SameOutside m.dmem d.dmem (fun p ↦ InRange D (hOf D.toNat) p ∨
    InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) p ∨ InRange (F + 80#64) 24 p)
  kept : Kept m.dmem d.dmem
  df : d.df = false

section
variable [Host] {k : Nat}

/-- **The copy to the first `memcpy`'s return.** -/
public theorem rc_part1 {rt : Runtime} (hp : Placed code k) {S : Nat} (hcpy : MemcpySpec rt S) {m : MachineData}
    {F u base D : BitVec 64} {stride r : Nat} (h : RcOk S m F u base D stride r) (hF : F.toNat % 16 = 0) (hdat : rt.DataOk (RcW S F D) m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + rc1Ret) ∧
      Rc1Done S m st.data F u D) ⟨m, Host.addrOf (k + rcAt)⟩ := by
  let env := r1T.env m (rRegions F) (fun _ ↦ 0) (Host.addrOf (k + rc1Ret)).toBitVec
  have hwf : env.WFRo := rc_wf h (T := r1T) rfl _ _ (m' := m) (Kept.refl _)
  have hs := h.stack
  have ht := h.top
  have h8 : 8 ≤ F.toNat := by omega
  have hdnw : D.toNat + 102400 ≤ 2 ^ 64 := h.dstNW
  have hdlt := h.dstNW
  have hunw : u.toNat + 102400 ≤ 2 ^ 64 := h.srcNW
  have hult := h.srcNW
  have hfD := h.frameD
  have hfU := h.frameU
  have hdu := h.dU
  unfold Apart at hfD hfU hdu
  rw [toNat_FS hs] at hfD hfU
  have hhl := hOf_lt D.toNat
  have hm0 : Match env r1T.S m := by
    obtain ⟨ha, hkn⟩ := rc_match_got (T := r1T) rfl rfl (m := m) (F := F)
      (fun _ ↦ 0) (Host.addrOf (k + rc1Ret)).toBitVec
      (fun i hi ↦ h.got.byte (List.mem_singleton_self _) hi)
    refine Tpl.match_of (by simp [RegionsOk, rRegions, r1T, rfSize]) (fun p hp ↦ ?_)
      (fun p hp ↦ by simp [r1T] at hp) (fun p hp ↦ by simp [r1T] at hp) ha hkn
      (fun p hp ↦ by simp [r1T] at hp)
    simp only [r1T, List.mem_singleton] at hp
    subst hp
    show m.regs.get64 .rsp = (F - 8#64) + BitVec.ofInt 64 8
    rw [show m.regs.get64 .rsp = rspOf m from rfl, h.rsp]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_F8 h8]
    simp only [BitVec.ofInt_ofNat, BitVec.toNat_ofNat]
    have := F.isLt
    omega
  have hD : rdS.eval env = D := by
    have l40 : env.load 0 40 8 = base := by
      rw [rc_load (o := 32) h8 _ _ h.f32]; simp
    have l56 : env.load 0 56 8 = BitVec.ofNat 64 stride := rc_load (o := 48) h8 _ _ h.f48
    simp only [rdS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [l40, l56, h.hD]
    show base + (m.regs.get64 .r14 * BitVec.ofNat 64 stride) * BitVec.ofNat 64 8 = _
    rw [h.r14]
  refine walk_then hp wR1_leaf hwf ⟨rfl, trivial⟩ rfl hm0 ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1, hret1⟩ := hl
  obtain ⟨hrdi, hrsi, hrdx, hr13, hrbx, hr12, hrsp, hrbp, hr14, hr15⟩ := wR1_regs
  have e_rdi : st1.data.regs.get64 .rdi = D := (hm1.regs _ _ hrdi).trans hD
  have e_rsi : st1.data.regs.get64 .rsi = u := by
    rw [hm1.regs _ _ hrsi]
    show env.load 0 (16 + 8) 8 = u
    rw [rc_load h8 _ _ h.f16]; simp
  have e_rdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (hOf D.toNat) :=
    (hm1.regs _ _ hrdx).trans (eval_rhS hD hdnw)
  have e_rsp : rspOf st1.data = F - 8#64 := by
    rw [rspOf, hm1.regs _ _ hrsp]
    show F - 8#64 + BitVec.ofInt 64 0 = _
    simp
  have hFo : ∀ o, o < 1248 → (F + BitVec.ofNat 64 o).toNat = F.toNat + o := fun o ho ↦
    toNat_Fo (by omega)
  -- Memory at the call: the start's outside the return address and the frame words written.
  have hso1 : SameOutside m.dmem st1.data.dmem (fun p ↦ InRange (F - 8#64) 8 p ∨
      InRange (F + 80#64) 24 p) := by
    refine (hm1.sameOutside_ro hwf).mono fun a ⟨wr, hw, b, sz, hb, h1, h2⟩ ↦ ?_
    rw [wR1_mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have hb0 : env.regions[0]? = some (F - 8#64, rfSize) := rfl
    rcases hw with rfl | rfl | rfl | rfl <;> simp only at hb h1 h2 <;> rw [hb0] at hb <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ Option.some.inj hb <;> rw [toNat_F8 h8] at h1 h2
    · exact .inl (by rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8]; omega)
    all_goals
      refine .inr ?_
      rw [inRange_iff (by rw [hFo 80 (by omega)]; omega), hFo 80 (by omega)]
      omega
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
        (dataOk_sub hdat (hso1.mono fun p hp ↦ .inr (hp.imp_left ret8)) fun p hp ↦ hp.elim (fun hp ↦ .inl ?_) fun hp ↦ .inr <| .inl (by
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
  have hFr : ∀ o, o + 8 ≤ 1248 → ∀ i < 8, ¬ (InRange D (hOf D.toNat) (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
      InRange (F - BitVec.ofNat 64 (S + 8)) S (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := by
    intro o ho i hi hin
    have e : (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = F.toNat + o + i := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rcases hin with hin | hin
    · rw [inRange_iff (by omega), e] at hin; omega
    · rw [inRange_iff (by rw [toNat_FS hs]; omega), e, toNat_FS hs] at hin; omega
  have hw2 : ∀ {o v}, o + 8 ≤ 1248 → WordAt st1.data.dmem (F + BitVec.ofNat 64 o) 8 v →
      WordAt st2.data.dmem (F + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    hw.of_agree fun i hi ↦ hso2 _ (hFr _ ho i hi)
  have hregs : ∀ r, calleeSaved r = true → wR1.S0.reg r = some (.reg r) →
      st2.data.regs.get64 r = m.regs.get64 r := fun r hc hr ↦
    (hr1 r hc).trans (hm1.regs _ _ hr)
  have hwr : ∀ {o : Nat} {v : Sym}, o + 16 ≤ rfSize → (∀ i < 8, findWrite 0 (o + 8 + i) wR1.S0.mem = some (v, i)) →
      WordAt st1.data.dmem (F + BitVec.ofNat 64 o) 8 (v.eval env).toNat := by
    intro o v ho hw
    have := hm1.bytesAt_write (show env.regions[0]? = some (F - 8#64, rfSize) from rfl) (by omega) hw
    rw [f8_add h8] at this
    exact wordAt_of_byteOf this
  have l136 : env.load 0 136 8 = D + 63#64 := by
    rw [rc_load (o := 128) h8 _ _ h.f128, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l168 : env.load 0 168 8 = u - D := by
    rw [rc_load (o := 160) h8 _ _ h.f160, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have eA : raS.eval env = D + BitVec.ofNat 64 (hOf D.toNat) := by
    simp only [raS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [l136]
    apply BitVec.eq_of_toNat_eq
    have e1 : (D + 63#64).toNat = D.toNat + 63 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have e2 : (D + BitVec.ofNat 64 (hOf D.toNat)).toNat = D.toNat + hOf D.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [ProverAsm.Witness.X64.Lanes.and_m64, e1, e2, hOf_eq]
  refine ⟨hpc2.trans hret1, ?_, ?_, ?_, ?_, hregs .rbp rfl hrbp, hregs .r14 rfl hr14, hregs .r15 rfl hr15, ?_, ?_,
    ?_, fun i hi ↦ ?_, ?_, fun p hp ↦ hk2 _ (hk1 _ hp), hdf2⟩
  · rw [hrsp2, e_rsp]; exact BitVec.sub_add_cancel F 8#64
  · rw [hr1 .r13 rfl, hm1.regs _ _ hr13, eA]
  · rw [hr1 .rbx rfl, hm1.regs _ _ hrbx]
    show env.load 0 168 8 + raS.eval env = _
    rw [l168, eA, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · rw [hr1 .r12 rfl, hm1.regs _ _ hr12, eval_rbS hD hdnw]
  · have := hwr (o := 96) (v := rdS) (by simp [rfSize]) wR1_w104
    rw [hD] at this
    exact hw2 (by decide) this
  · have := hwr (o := 88) (v := rtS) (by simp [rfSize]) wR1_w96
    rw [eval_rtS hD hdnw, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 102400 - hOf D.toNat < 2 ^ 64 by omega)] at this
    exact hw2 (by decide) this
  · have := hwr (o := 80) (v := rhS) (by simp [rfSize]) wR1_w88
    rw [eval_rhS hD hdnw, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show hOf D.toNat < 2 ^ 64 by omega)] at this
    exact hw2 (by decide) this
  · -- The destination's first bytes.
    have hDi : (D + BitVec.ofNat 64 i).toNat = D.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hsc' _ fun hin ↦ by
      rw [inRange_iff (by rw [toNat_FS hs]; omega), hDi, toNat_FS hs] at hin; omega]
    rw [hby i (by simp [NativeRustcX64.bytesOf]; omega)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    have hUi : (u + BitVec.ofNat 64 i).toNat = u.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hn1 : ¬ (InRange (F - 8#64) 8 (u + BitVec.ofNat 64 i) ∨
        InRange (F + 80#64) 24 (u + BitVec.ofNat 64 i)) := by
      rintro (h' | h')
      · rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8, hUi] at h'; omega
      · rw [inRange_iff (by rw [hFo 80 (by omega)]; omega), hFo 80 (by omega), hUi] at h'; omega
    have hmap := hk1 _ (h.srcM i (by omega))
    rw [hso1 _ hn1] at hmap ⊢
    revert hmap
    cases m.dmem.get? (u + BitVec.ofNat 64 i) <;> simp
  · intro p hp
    have a1 : ¬ (InRange D (hOf D.toNat) p ∨ InRange (F - BitVec.ofNat 64 (S + 8)) S p) := by
      rintro (h' | h')
      · exact hp (.inl h')
      · refine hp (.inr (.inl ?_))
        rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs] at h' ⊢; omega
    have a2 : ¬ (InRange (F - 8#64) 8 p ∨ InRange (F + 80#64) 24 p) := by
      rintro (h' | h')
      · refine hp (.inr (.inl ?_))
        rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8] at h'
        rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs]; omega
      · exact hp (.inr (.inr h'))
    rw [hso2 p a1, hso1 p a2]

end

/-- After the loop: RSP, the registers the tail reads, the frame words, the destination's first
`h + rbOf h` bytes `u`'s, memory as it was outside `RcW`. -/
public structure Rc2Done [Kraken.Labels] (S : Nat) (m d : MachineData) (F u D : BitVec 64) : Prop where
  rsp : rspOf d = F
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (rbOf (hOf D.toNat))
  rbp : d.regs.get64 .rbp = m.regs.get64 .rbp
  r14 : d.regs.get64 .r14 = m.regs.get64 .r14
  r15 : d.regs.get64 .r15 = m.regs.get64 .r15
  f16 : WordAt d.dmem (F + 16#64) 8 u.toNat
  f96 : WordAt d.dmem (F + 96#64) 8 D.toNat
  f88 : WordAt d.dmem (F + 88#64) 8 (102400 - hOf D.toNat)
  f80 : WordAt d.dmem (F + 80#64) 8 (hOf D.toNat)
  head : ∀ i < hOf D.toNat + rbOf (hOf D.toNat), d.dmem.get? (D + BitVec.ofNat 64 i) =
    m.dmem.get? (u + BitVec.ofNat 64 i)
  same : SameOutside m.dmem d.dmem (RcW S F D)
  kept : Kept m.dmem d.dmem
  df : d.df = false

section
variable [Kraken.Labels]

/-- The second walk's ghosts: R13 `A`, RBX `Sv`, R12 the bound. -/
@[expose] public def rVars2 (A Sv : BitVec 64) (B : Nat) (j : Nat) : BitVec 64 :=
  if j = 70 then A else if j = 72 then Sv else if j = 61 then BitVec.ofNat 64 B else 0

/-- The third walk's ghost: R12 the bound. -/
@[expose] public def rVars3 (B : Nat) (j : Nat) : BitVec 64 :=
  if j = 61 then BitVec.ofNat 64 B else 0

/-- A byte of the frame is in no other region the copy writes. -/
theorem frame_not_rcw {S : Nat} {m : MachineData} {F u base D : BitVec 64} {stride r : Nat}
    (h : RcOk S m F u base D stride r) {o i : Nat} (ho : o + 8 ≤ 80) (hi : i < 8) :
    ¬ RcW S F D (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hs := h.stack
  have ht := h.top
  have hfD := h.frameD
  unfold Apart at hfD
  rw [toNat_FS hs] at hfD
  have e : (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = F.toNat + o + i := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have e80 : (F + 80#64).toNat = F.toNat + 80 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hdnw : D.toNat + 102400 ≤ 2 ^ 64 := h.dstNW
  have hdlt := h.dstNW
  rintro (h' | h' | h')
  · rw [inRange_iff (by omega), e] at h'; omega
  · rw [inRange_iff (by rw [toNat_FS hs]; omega), e, toNat_FS hs] at h'; omega
  · rw [inRange_iff (by rw [e80]; omega), e80, e] at h'; omega

/-- A byte of `u` is in no region the copy writes. -/
theorem src_not_rcw {S : Nat} {m : MachineData} {F u base D : BitVec 64} {stride r : Nat}
    (h : RcOk S m F u base D stride r) {i : Nat} (hi : i < 102400) :
    ¬ RcW S F D (u + BitVec.ofNat 64 i) := by
  have hs := h.stack
  have ht := h.top
  have hfU := h.frameU
  have hdu := h.dU
  have hunw : u.toNat + 102400 ≤ 2 ^ 64 := h.srcNW
  have hult := h.srcNW
  have hdnw : D.toNat + 102400 ≤ 2 ^ 64 := h.dstNW
  have hdlt := h.dstNW
  unfold Apart at hfU hdu
  rw [toNat_FS hs] at hfU
  have e : (u + BitVec.ofNat 64 i).toNat = u.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e80 : (F + 80#64).toNat = F.toNat + 80 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rintro (h' | h' | h')
  · rw [inRange_iff (by omega), e] at h'; omega
  · rw [inRange_iff (by rw [toNat_FS hs]; omega), e, toNat_FS hs] at h'; omega
  · rw [inRange_iff (by rw [e80]; omega), e80, e] at h'; omega

end

section
variable [Host] {k : Nat}

/-- **From the first `memcpy`'s return to the loop's exit.** -/
public theorem rc_part2 (hp : Placed code k) {S : Nat} {m d : MachineData}
    {F u base D : BitVec 64} {stride r : Nat} (h : RcOk S m F u base D stride r)
    (h1 : Rc1Done S m d F u D) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + rlOut) ∧
      Rc2Done S m st.data F u D) ⟨d, Host.addrOf (k + rc1Ret)⟩ := by
  have hs := h.stack
  have ht := h.top
  have hdnw : D.toNat + 102400 ≤ 2 ^ 64 := h.dstNW
  have hdlt := h.dstNW
  have hunw : u.toNat + 102400 ≤ 2 ^ 64 := h.srcNW
  have hult := h.srcNW
  have hdu := h.dU
  unfold Apart at hdu
  have hhl := hOf_lt D.toNat
  have hBl := rbOf_le (hOf D.toNat)
  have hBg := rbOf_ge hhl
  have hBm := rbOf_mod (hOf D.toNat)
  let A := D + BitVec.ofNat 64 (hOf D.toNat)
  let Sv := u + BitVec.ofNat 64 (hOf D.toNat)
  let env := r2T.env d [] (rVars2 A Sv (rbOf (hOf D.toNat))) 0
  have hwf : env.WFRo :=
    Tpl.wf_of (fun e he ↦ by simp at he) (fun r r' b b' n n' _ _ hb ↦ by simp at hb)
  have hm2 : Match env r2T.S d := by
    refine Tpl.match_of (by simp [RegionsOk, r2T]) (fun p hp ↦ ?_) (fun p hp ↦ by
      simp [r2T] at hp) (fun p hp ↦ by simp [r2T] at hp) (fun p hp ↦ by simp [r2T] at hp)
      (fun wr hw ↦ by simp [r2T] at hw) (fun p hp ↦ by simp [r2T] at hp)
    simp only [r2T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h1.r13
    · exact h1.rbx
    · exact h1.r12
  refine walk_then hp wR2_leaf hwf ⟨trivial, trivial⟩ rfl hm2 ⟨fun st3 hl ↦ ?_, trivial⟩
  obtain ⟨hm3, -, hpc3⟩ := hl
  obtain ⟨hrax, hmem, -⟩ := wR2_regs
  have hd3 : st3.data.dmem = d.dmem := hm3.dmem_eq_ro hwf hmem
  obtain ⟨kr13, krbx, kr12, kkeep⟩ := wR2_keep
  have hreg3' : ∀ r ∈ [Reg64.rsp, .rbp, .r14, .r15], st3.data.regs.get64 r = d.regs.get64 r :=
    fun r hr ↦ hm3.regs _ _ (kkeep r hr)
  have hAn : A.toNat = D.toNat + (hOf D.toNat) := by
    show (D + BitVec.ofNat 64 (hOf D.toNat)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hSn : Sv.toNat = u.toNat + (hOf D.toNat) := by
    show (u + BitVec.ofNat 64 (hOf D.toNat)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hloop : RLoopOk st3.data A Sv (rbOf (hOf D.toNat)) 0 := by
    refine ⟨hm3.regs _ _ kr13, hm3.regs _ _ krbx, hm3.regs _ _ kr12,
      hm3.regs _ _ hrax, by omega, hBm, rfl, by omega, by rw [hAn]; exact hOf_mod _,
      fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, ?_, ?_⟩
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
  have hnt := ProverAsm.Witness.X64.Tramp.ntLoop (head := Host.addrOf (k + rlAt))
    (out := Host.addrOf (k + rlOut)) (A := A) (Sv := Sv) (B := rbOf (hOf D.toNat))
    (fun c m ↦ RLoopOk m A Sv (rbOf (hOf D.toNat)) c)
    (fun a b ↦ (∀ r, r ≠ .rax → r ≠ .rcx → b.regs.get64 r = a.regs.get64 r) ∧ b.df = a.df)
    (fun {_ _ _} ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨fun r (ha : r ≠ .rax) (hc : r ≠ .rcx) ↦
      (h3 r ha hc).trans (h1 r ha hc), h4.trans h2⟩)
    (by unfold NoWrap; rw [hAn]; omega) (by unfold NoWrap; rw [hSn]; omega)
    (by unfold Apart; rw [hAn, hSn]; omega)
    (fun c m _ hc ↦ rloop_iter hp c m hc) ((rbOf (hOf D.toNat)) / 64 - 1) (c := 0) (by omega) hloop
  refine hnt.mono fun st4 ⟨hpc4, hby4, hso4, hk4, hr4, hdf4⟩ ↦ ?_
  simp only [Nat.sub_zero, BitVec.add_zero] at hby4 hso4
  simp only at hd3 hm3 hreg3'
  have hInA : ∀ p, InRange A (rbOf (hOf D.toNat)) p → InRange D 102400 p := by
    intro p hp'
    rw [inRange_iff (by rw [hAn]; omega), hAn] at hp'
    rw [inRange_iff (by omega)]; omega
  have hfr : ∀ {o v}, o + 8 ≤ 1248 → WordAt d.dmem (F + BitVec.ofNat 64 o) 8 v →
      WordAt st4.data.dmem (F + BitVec.ofNat 64 o) 8 v := by
    intro o v ho hw
    refine hw.of_agree fun i hi ↦ ?_
    rw [hso4 _ fun hin ↦ ?_, hd3]
    have e : (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = F.toNat + o + i := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hfD := h.frameD
    unfold Apart at hfD
    rw [toNat_FS hs] at hfD
    have := hInA _ hin
    rw [inRange_iff (by omega), e] at this
    omega
  have hsame1 : SameOutside m.dmem d.dmem (RcW S F D) := h1.same.mono fun p hp' ↦ by
    rcases hp' with h' | h' | h'
    · left
      rw [inRange_iff (by omega)] at h' ⊢; omega
    · exact .inr (.inl h')
    · exact .inr (.inr h')
  refine ⟨hpc4, ?_, ?_, ?_, ?_, ?_, ?_, hfr (by decide) h1.f96, hfr (by decide) h1.f88,
    hfr (by decide) h1.f80, fun i hi ↦ ?_, fun p hp' ↦ ?_, fun p hp' ↦ hk4 _ (by rw [hd3]; exact h1.kept _ hp'),
    hdf4.trans (hm3.df.trans h1.df)⟩
  · rw [rspOf, hr4 .rsp (by decide) (by decide), hreg3' .rsp (by simp)]; exact h1.rsp
  · rw [hr4 .r12 (by decide) (by decide), hm3.regs _ _ kr12]; rfl
  · rw [hr4 .rbp (by decide) (by decide), hreg3' .rbp (by simp)]; exact h1.rbp
  · rw [hr4 .r14 (by decide) (by decide), hreg3' .r14 (by simp)]; exact h1.r14
  · rw [hr4 .r15 (by decide) (by decide), hreg3' .r15 (by simp)]; exact h1.r15
  · exact hfr (by decide) (h.f16.of_agree fun i hi ↦ (hsame1 _ (frame_not_rcw h (by decide) hi)))
  · by_cases hih : i < (hOf D.toNat)
    · rw [hso4 _ fun hin ↦ ?_, hd3]
      · exact h1.head i hih
      · rw [inRange_iff (by rw [hAn]; omega), hAn, BitVec.toNat_add, BitVec.toNat_ofNat] at hin
        omega
    · have := hby4 (i - (hOf D.toNat)) (by omega)
      have e1 : A + BitVec.ofNat 64 (i - (hOf D.toNat)) = D + BitVec.ofNat 64 i := by
        show D + BitVec.ofNat 64 (hOf D.toNat) + BitVec.ofNat 64 (i - (hOf D.toNat)) = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (hOf D.toNat) + (i - (hOf D.toNat)) = i by omega]
      have e2 : Sv + BitVec.ofNat 64 (i - (hOf D.toNat)) = u + BitVec.ofNat 64 i := by
        show u + BitVec.ofNat 64 (hOf D.toNat) + BitVec.ofNat 64 (i - (hOf D.toNat)) = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (hOf D.toNat) + (i - (hOf D.toNat)) = i by omega]
      rw [e1, e2, hd3] at this
      rw [this]
      exact (hsame1 _ (src_not_rcw h (by omega)))
  · rw [hso4 p fun hin ↦ hp' (.inl (hInA _ hin)), hd3]
    exact hsame1 p hp'

/-- **From the loop's exit to the second `memcpy`'s return.** -/
public theorem rc_part3 {rt : Runtime} (hp : Placed code k) {S : Nat} (hcpy : MemcpySpec rt S) {m d : MachineData}
    {F u base D : BitVec 64} {stride r : Nat} (h : RcOk S m F u base D stride r)
    (h2 : Rc2Done S m d F u D) (hF : F.toNat % 16 = 0) (hdat : rt.DataOk (RcW S F D) m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + rc2Ret) ∧
      RcPost S m st.data F u D) ⟨d, Host.addrOf (k + rlOut)⟩ := by
  have hs := h.stack
  have ht := h.top
  have h8 : 8 ≤ F.toNat := by omega
  have hdnw : D.toNat + 102400 ≤ 2 ^ 64 := h.dstNW
  have hdlt := h.dstNW
  have hunw : u.toNat + 102400 ≤ 2 ^ 64 := h.srcNW
  have hult := h.srcNW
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
  let env := r3T.env d (rRegions F) (rVars3 (rbOf (hOf D.toNat)))
    (Host.addrOf (k + rc2Ret)).toBitVec
  have hwf : env.WFRo := rc_wf h (T := r3T) rfl _ _ (m' := d) h2.kept
  -- `memcpy`'s GOT slot, which the copy does not write.
  have hgot : ∀ i < 8, d.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      some (byteOf (Kraken.Labels.label! "memcpy").toBitVec i) := by
    intro i hi
    rw [h2.same _ ?_, h.got.byte (List.mem_singleton_self _) hi]
    obtain ⟨-, hgnw, hgst, hgar⟩ := h.got.1 "memcpy" (List.mem_singleton_self _)
    have hgF := hgar (F, 1248) (by simp)
    have hgD := hgar (D, 102400) (by simp)
    simp only at hgF hgD
    unfold NoWrap at hgnw
    unfold Apart at hgst hgF hgD
    rw [h.rsp, toNat_FS hs] at hgst
    have e : (gotAddr "memcpy" + BitVec.ofNat 64 i).toNat = (gotAddr "memcpy").toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e80 : (F + 80#64).toNat = F.toNat + 80 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rintro (h' | h' | h')
    · rw [inRange_iff (by omega), e] at h'; omega
    · rw [inRange_iff (by rw [toNat_FS hs]; omega), e, toNat_FS hs] at h'; omega
    · rw [inRange_iff (by rw [e80]; omega), e80, e] at h'; omega
  have hm3 : Match env r3T.S d := by
    obtain ⟨ha, hkn⟩ := rc_match_got (T := r3T) rfl rfl (m := d) (F := F) _ _ hgot
    refine Tpl.match_of (by simp [RegionsOk, rRegions, r3T, rfSize]) (fun p hp ↦ ?_)
      (fun p hp ↦ by simp [r3T] at hp) (fun p hp ↦ by simp [r3T] at hp) ha hkn
      (fun p hp ↦ by simp [r3T] at hp)
    simp only [r3T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show d.regs.get64 .rsp = (F - 8#64) + BitVec.ofInt 64 8
      rw [show d.regs.get64 .rsp = rspOf d from rfl, h2.rsp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, toNat_F8 h8]
      simp only [BitVec.ofInt_ofNat, BitVec.toNat_ofNat]
      have := F.isLt
      omega
    · exact h2.r12
  have hoS : roS.eval env = BitVec.ofNat 64 (rbOf (hOf D.toNat) + hOf D.toNat) := by
    show BinOp.apply .add .W64 (env.load 0 (80 + 8) 8) (BitVec.ofNat 64 (rbOf (hOf D.toNat))) = _
    rw [rc_load h8 _ _ h2.f80]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  refine walk_then hp wR3_leaf hwf ⟨rfl, trivial⟩ rfl hm3 ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1, hret1⟩ := hl
  obtain ⟨hrdi, hrsi, hrdx, hrsp, hmem, hkeep⟩ := wR3_regs
  let o := rbOf (hOf D.toNat) + hOf D.toNat
  let tl := 102400 - hOf D.toNat - rbOf (hOf D.toNat)
  have hoD : o = rbOf (hOf D.toNat) + hOf D.toNat := rfl
  have htD : tl = 102400 - hOf D.toNat - rbOf (hOf D.toNat) := rfl
  have e_rdi : st1.data.regs.get64 .rdi = D + BitVec.ofNat 64 o := by
    rw [hm1.regs _ _ hrdi]
    show roS.eval env + env.load 0 (96 + 8) 8 = _
    rw [hoS, rc_load h8 _ _ h2.f96, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
  have e_rsi : st1.data.regs.get64 .rsi = u + BitVec.ofNat 64 o := by
    rw [hm1.regs _ _ hrsi]
    show env.load 0 (16 + 8) 8 + roS.eval env = _
    rw [hoS, rc_load h8 _ _ h2.f16, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e_rdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 tl := by
    rw [hm1.regs _ _ hrdx]
    show BinOp.apply .and .W32 (env.load 0 (88 + 8) 8) (BitVec.ofNat 64 63) = _
    rw [rc_load h8 _ _ h2.f88]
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
        (dataOk_sub hdat (fun p hp ↦ (hso1 p fun h' ↦ hp (.inr (.inl (ret8 h')))).trans (h2.same p hp)) fun p hp ↦ hp.elim (fun hp ↦ .inl ?_) fun hp ↦ .inr <| .inl (by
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
  have hregs : ∀ r ∈ [Reg64.rbp, .r14, .r15], st2.data.regs.get64 r = d.regs.get64 r :=
    fun r hr ↦ (hsv r (by revert hr; decide +revert)).trans (hm1.regs _ _ (hkeep r hr))
  -- A byte of the destination below `o`, or of `u`, is in neither write of the call.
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
  have hnF8 : ∀ p, ¬ RcW S F D p → ¬ InRange (F - 8#64) 8 p := by
    intro p hp hin
    refine hp (.inr (.inl ?_))
    rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8] at hin
    rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs]; omega
  refine ⟨hpc2.trans hret1, ⟨?_, ?_, ?_, ?_, fun i hi ↦ ?_, fun p hp' ↦ ?_,
    fun p hp' ↦ hk2 _ (hkm _ hp'), hdf2⟩⟩
  · rw [hrsp2, e_rsp]; exact BitVec.sub_add_cancel F 8#64
  · rw [hregs .rbp (by simp)]; exact h2.rbp
  · rw [hregs .r14 (by simp)]; exact h2.r14
  · rw [hregs .r15 (by simp)]; exact h2.r15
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
        have hnu := src_not_rcw h hi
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
      · refine hp' (.inr (.inl ?_))
        rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs] at hin ⊢; omega
    rw [hso2 p hnot, hso1 p (hnF8 p hp'), h2.same p hp']

/-- **A round's stream copy**: from `468`, under `memcpy`'s contract, the machine reaches `509`
with the slot's round `D` holding `u`'s 102400 bytes (`RcPost`). -/
public theorem roundCopy_spec {rt : Runtime} (hp : Placed code k) {S : Nat} (hcpy : MemcpySpec rt S) {m : MachineData}
    {F u base D : BitVec 64} {stride r : Nat} (h : RcOk S m F u base D stride r) (hF : F.toNat % 16 = 0) (hdat : rt.DataOk (RcW S F D) m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + rc2Ret) ∧
      RcPost S m st.data F u D) ⟨m, Host.addrOf (k + rcAt)⟩ :=
  (rc_part1 hp hcpy h hF hdat).bind fun st1 ⟨hpc1, h1⟩ ↦ by
    obtain ⟨d1, pc1⟩ := st1
    simp only at hpc1
    subst hpc1
    exact (rc_part2 hp h h1).bind fun st2 ⟨hpc2, h2⟩ ↦ by
      obtain ⟨d2, pc2⟩ := st2
      simp only at hpc2
      subst hpc2
      exact rc_part3 hp hcpy h h2 hF hdat

end

end ProverAsm.Witness.X64.BlockLanes.Slot
