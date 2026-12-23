module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.HeadStep
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopEmpty
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopOff

/-!
# `Mem::spread` (x86-64): the pop and the links' probe

`pop_probe`: from the pop (`AtTop`, directive `34`) with the stack `p :: todo`, `wPop` takes the
top `p` off the stack (RBP one down, the stack's pointer at the frame's `16`), hashes it and starts
the links' probe at `49`; the probe (`group_loop`, ended by `hasEmpty_of_gen`) reaches the hit at
the bucket `find` names (`PopHit`, `83`) or the miss where `find` finds nothing (`PopMiss`, `113`).

`Popped c s th todo p m`: the facts at either, the stack `todo` without `p` (`TodoAt`), the probe's
(`ProbeAt`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.MemSpread
open ProverX64V3Clmul.Pool.Fixups (load_eval)
open ProverAsm.Model.Segments (foldHash)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

@[expose] public section

/-- **After the pop** of `p`: the head's facts with the stack `todo`, RBP its length, the stack's
pointer at the frame's `16`; the links' probe's facts for `p` (`ProbeAt`). -/
structure Popped [Kraken.Labels] (c : SCtx) (s : St) (th : VecHdr) (todo : List Nat) (p : Nat)
    (m : MachineData) : Prop where
  inv : SInv c s (th.block 4) m
  regs : BodyRegs c m
  rbp : reg m .rbp = BitVec.ofNat 64 todo.length
  out : WordAt m.dmem (c.F + 56#64) 8 c.out.toNat
  v : VFrame c m.dmem
  stack : TodoAt c th todo m.dmem
  saved : Saved0 c m.dmem
  cells : ∀ q ∈ todo, q < 2 ^ 32
  probe : ProbeAt c.F c.ma c.vp s.hm.ctrl s.hm.t p m

variable [Host]

/-- The hit: at `83`, R8 the bucket `I` that `find` names, R9 its end. -/
def PopHit (c : SCtx) (k : Nat) (x : Mem GPow) (p : Nat) (todo : List Nat) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (k + 83) ∧ ∃ s th I, s.x = x ∧ Popped c s th todo p st.data ∧
    s.hm.t.find p = some I ∧ reg st.data .r8 = BitVec.ofNat 64 I ∧
    reg st.data .r9 = s.hm.ctrl - BitVec.ofNat 64 (32 * I)

/-- The miss: at `113`, `find` finding nothing, R10 `-1`. -/
def PopMiss (c : SCtx) (k : Nat) (x : Mem GPow) (p : Nat) (todo : List Nat) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (k + 113) ∧ ∃ s th, s.x = x ∧ Popped c s th todo p st.data ∧
    s.hm.t.find p = none ∧ reg st.data .r10 = 18446744073709551615#64

end

public section

variable [Kraken.Labels] {c : SCtx} {s : St} {th : VecHdr} {todo : List Nat} {p : Nat}

/-- What the probe keeps keeps the pop's facts. -/
theorem Popped.of_same {m m' : MachineData} (hP : c.Pre) (h : Popped c s th todo p m)
    (hs : Same m m') : Popped c s th todo p m' := by
  have hs' := hs
  obtain ⟨hd, hr, h12, h15, hk, -, hdf⟩ := hs
  have hrbp : reg m' .rbp = reg m .rbp := hk .rbp (by simp [probeKept])
  exact ⟨h.inv.of_same hP hd hdf, ⟨hr.trans h.regs.1, h12.trans h.regs.2.1, h15.trans h.regs.2.2⟩,
    hrbp.trans h.rbp, hd ▸ h.out, hd ▸ h.v, hd ▸ h.stack, hd ▸ h.saved, h.cells,
    h.probe.of_same hs'⟩

omit [Kraken.Labels] in
/-- The popped cell's address: `RAX + 4 RBP - 4`, RBP the stack's length `L + 1`. -/
theorem popA_arith (L : Nat) (hL : 4 * (L + 1) < 2 ^ 64) :
    BitVec.ofNat 64 (L + 1) * BitVec.ofNat 64 4 + BitVec.ofNat 64 (2 ^ 64 - 4) =
      BitVec.ofNat 64 (4 * L) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 4 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (show (L + 1) * 4 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 ^ 64 - 4 < 2 ^ 64 by decide),
    show (L + 1) * 4 + (2 ^ 64 - 4) = 4 * L + 2 ^ 64 by omega, Nat.add_mod_right]

omit [Kraken.Labels] in
/-- RBP one down. -/
theorem ofNat_succ_sub_one (L : Nat) :
    BitVec.ofNat 64 (L + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 L := by
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

omit [Kraken.Labels] in
/-- The stack's top, last. -/
theorem reverse_cons_last (p : Nat) (todo : List Nat) :
    (p :: todo).reverse[todo.length]'(by simp) = p := by
  simp

omit [Kraken.Labels] in
/-- The stack below its top. -/
theorem reverse_cons_lt (p : Nat) (todo : List Nat) {i : Nat} (hi : i < todo.length) :
    (p :: todo).reverse[i]'(by simp; omega) = todo.reverse[i]'(by simpa using hi) := by
  simp only [List.reverse_cons]
  exact List.getElem_append_left (by simpa using hi)

/-- **The links' probe's facts** in a body state of the invariant: RBX the control bytes, RSI the
mask, EDX the cell, XMM0 its `h2`. -/
theorem SInv.probeAt {m : MachineData} (h : SInv c s (th.block 4) m) (hP : c.Pre)
    (hr : BodyRegs c m) (hrbx : reg m .rbx = s.hm.ctrl)
    (hrsi : reg m .rsi = BitVec.ofNat 64 s.hm.t.mask) (hrdx : (reg m .rdx).toNat % 2 ^ 32 = p)
    (hh2 : ProverX64V3Clmul.Pool.Fixups.H2At (m.zmms.get512 .mm0) (ProverAsm.Model.Segments.h2 (foldHash p)).toNat) :
    ProbeAt c.F c.ma c.vp s.hm.ctrl s.hm.t p m := by
  have H := h.held.full
  refine ⟨h.base hP, hr.1, hr.2.1, hr.2.2, hrbx, hrsi, hrdx, hh2, H.mem.links.hdr.ctrlBytes,
    fun pos hpos ↦ h.grp_off hP hpos,
    fun I hI hf ↦ ⟨h.bucket_off hP (h.mask_ne_of_full hI hf) hI, (H.mem.links.full I hI hf).1⟩,
    fun pos hpos j hj hf ↦ ?_, ?_⟩
  · obtain ⟨g, -, hm, -, hc, -, -, mp, hgr, -⟩ := H.linksGen
    have := hgr.shape.ctrl_full (hm ▸ hpos) hj (by show (g.ctrl _).toNat < 0x80; rw [hc]; exact hf)
    simp only [hc, hm] at this
    rw [← this]
    exact hf
  · have := ProverX64V3Clmul.Pool.Fixups.wordAt_lt (links_words H).2
    exact this.trans_eq (by norm_num)

end

public section

variable [Host] {c : SCtx} {todo : List Nat} {p : Nat} {k : Nat}

/-- **The pop and the probe**: from the pop with the stack `p :: todo`, the hit at the bucket
`find` names, or the miss. -/
theorem pop_probe (hP : c.Pre) (hp : Placed code k) {x : Mem GPow} {st : MachineState}
    (h : AtTop c k x (p :: todo) st) :
    Eventually (step1 Host.exe) (fun st' ↦ PopHit c k x p todo st' ∨ PopMiss c k x p todo st') st := by
  obtain ⟨hpc, s, th, rfl, H⟩ := h
  have hlen : todo.length + 1 ≤ th.cap.toNat := by have := H.stack.2.1; simpa using this
  have hcap : 4 * th.cap.toNat < 2 ^ 63 := H.stack.2.2.1
  have hc0 : th.cap ≠ 0 := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hblk : th.block 4 = [(th.ptr, 4 * th.cap.toNat)] := VecHdr.block_of_ne hc0
  have hbt : (th.ptr, 4 * th.cap.toNat) ∈ s.hm.blocks s.x ++ th.block 4 :=
    List.mem_append_right _ (by rw [hblk]; exact List.mem_singleton_self _)
  have hO := H.inv.off_held hP hbt
  have hcellO : Off c.F c.ma st.data.dmem (th.ptr + BitVec.ofNat 64 (4 * todo.length)) 4 :=
    Off.sub hO (by show 4 * todo.length + 4 ≤ 4 * th.cap.toNat; omega) (by decide)
  -- `wPop`: the cell at `RAX + 4 RBP - 4` (region 3).
  let env := senv c.F c.ma c.vp st.data [(th.ptr + BitVec.ofNat 64 (4 * todo.length), 4)] [3]
  have hwf : env.WFRo := senv_wf (H.inv.base hP)
    (fun e he ↦ by rw [List.mem_singleton.mp he]; exact hcellO)
    (fun i hi hro ↦ by simp at hi; subst hi; exact absurd (List.mem_singleton_self 3) hro)
  have hb3 : env.base 3 = th.ptr + BitVec.ofNat 64 (4 * todo.length) := senv_base (r := 0) rfl
  have hm : Match env popS st.data :=
    match_body (sizes := [4]) ⟨rfl, trivial⟩ trivial H.regs.1 H.regs.2.1 H.regs.2.2 trivial ⟨by
      show popA.eval env = env.base 3 + BitVec.ofInt 64 0
      rw [popA, eval_mkAdd64, eval_mkAdd64, eval_mkBin]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      change reg st.data .rax + reg st.data .rbp * BitVec.ofNat 64 4 +
        BitVec.ofNat 64 (2 ^ 64 - 4) = _
      rw [H.rax, H.rbp, hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
        List.length_cons, BitVec.add_assoc, popA_arith todo.length (by omega)], trivial⟩
  obtain ⟨hrbx, hrcx, hrdx, hrsi, hrdi, hrbp, hmm0, hrsp, -, hr12, hr15, hmem⟩ := wPop_S0
  refine walk_then hp wPop_eq hwf (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  -- The leaf: the stack's pointer at `16`, its length at `48`.
  have hwr : ∀ w ∈ wPop.S0.mem, w.r = 0 ∧ ((w.off = 16 ∧ w.n = 8) ∨ (w.off = 48 ∧ w.n = 8)) := by
    intro w hw
    rw [hmem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  have I1 : SInv c s (th.block 4) st1.data := H.inv.leaf hP hwf rfl rfl hm1
    (fun w hw ↦ .inl ⟨(hwr w hw).1, by have := hwr w hw; omega⟩) (hm1.df.trans H.inv.df)
  have kw : ∀ o, o + 8 ≤ frameBytes → (o + 8 ≤ 16 ∨ (24 ≤ o ∧ o + 8 ≤ 48) ∨ 56 ≤ o) → ∀ v,
      WordAt st.data.dmem (c.F + BitVec.ofNat 64 o) 8 v →
        WordAt st1.data.dmem (c.F + BitVec.ofNat 64 o) 8 v :=
    fun o ho hs v hv ↦ word_kept hm1 (r := 0) rfl ho (fun w hw _ ↦ by have := hwr w hw; omega) hv
  have hoff : ∀ q, InRegions (th.block 4) q → st1.data.dmem.get? q = st.data.dmem.get? q := by
    rintro q ⟨b, hb, hq⟩
    rw [hblk, List.mem_singleton] at hb
    subst hb
    exact leaf_off_frame hm1 hwf rfl (fun w hw ↦ ⟨(hwr w hw).1, by
      have := hwr w hw; unfold frameBytes; omega⟩)
      (not_inRange_of_apart' hO.2.1 (H.inv.base hP).frameNw (apart_symm' hO.2.2.1) hq)
  have hrsp1 : rspOf st1.data = c.F + 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [leaf_ptr hm1 hrsp, senv_base0]; rfl
  have hr121 : reg st1.data .r12 = c.ma := by
    show st1.data.regs.get64 .r12 = _
    rw [leaf_ptr hm1 hr12, senv_base1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hr151 : reg st1.data .r15 = c.vp := by
    show st1.data.regs.get64 .r15 = _
    rw [leaf_ptr hm1 hr15, senv_base2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrbp1 : reg st1.data .rbp = BitVec.ofNat 64 todo.length := by
    refine (hm1.regs .rbp _ hrbp).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    change reg st.data .rbp - BitVec.ofNat 64 1 = _
    rw [H.rbp, List.length_cons, ofNat_succ_sub_one]
  -- The cell `p`, its hash and `h2`.
  have hp32 : p < 2 ^ 32 := H.cells p List.mem_cons_self
  have hkey : (Sym.load 3 0 4).eval env = BitVec.ofNat 64 p := load_eval (by
    rw [hb3, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have := H.stack.2.2.2 todo.length (by simp)
    rwa [reverse_cons_last] at this)
  have hkey' : env.load 3 0 4 = BitVec.ofNat 64 p := hkey
  have hrdx1 : (reg st1.data .rdx).toNat % 2 ^ 32 = p := by
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hrdx, show keyS = Sym.load 3 0 4 from rfl,
      hkey, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), Nat.mod_eq_of_lt hp32]
  have hrcx1 : reg st1.data .rcx = BitVec.ofNat 64 (foldHash p) :=
    (hm1.regs .rcx _ hrcx).trans (eval_hashS hkey' hp32)
  have hrdi1 : reg st1.data .rdi = 0#64 := (hm1.regs .rdi _ hrdi).trans rfl
  have hrbx1 : reg st1.data .rbx = s.hm.ctrl := (hm1.regs .rbx _ hrbx).trans
    (eval_load8 (by rw [senv_base1]; exact (links_words H.inv.held.full).1))
  have hrsi1 : reg st1.data .rsi = BitVec.ofNat 64 s.hm.t.mask := (hm1.regs .rsi _ hrsi).trans
    (load_eval (by rw [senv_base1]; exact (links_words H.inv.held.full).2))
  have hh2 := h2At_of_h2L hkey' hp32 (hm1.vregs .mm0 _ hmm0)
  -- The stack without `p`.
  have hstk : TodoAt c th todo st1.data.dmem := by
    obtain ⟨⟨hcapw, hptrw⟩, -, -, hw⟩ := H.stack
    have e : c.F + 32#64 + 8#64 = c.F + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
    rw [e] at hptrw
    refine ⟨⟨⟨kw 32 (by decide) (by omega) _ hcapw, ?_⟩, by omega, hcap, fun i hi ↦ ?_⟩, ?_⟩
    · rw [e]; exact kw 40 (by decide) (by omega) _ hptrw
    · have := hw i (by simp; omega)
      rw [reverse_cons_lt p todo hi] at this
      exact vec_word (n := todo.length + 1) (by omega) hlen hoff this
    · have := word_written hm1 (r := 0) rfl (o := 16) (by decide) (v := .reg .rax)
        (fun i hi ↦ by rw [hmem]; interval_cases i <;> rfl)
      rwa [show (Sym.reg .rax).eval env = reg st.data .rax from rfl, H.rax] at this
  have hA : Popped c s th todo p st1.data :=
    ⟨I1, ⟨hrsp1, hr121, hr151⟩, hrbp1, kw 56 (by decide) (by omega) _ H.out,
      VFrame.kept hm1 rfl (fun w hw _ ↦ by have := hwr w hw; omega) H.v, hstk,
      Saved0.kept hm1 rfl (fun w hw _ ↦ by have := hwr w hw; omega) H.saved,
      fun q hq ↦ H.cells q (List.mem_cons_of_mem _ hq),
      I1.probeAt hP ⟨hrsp1, hr121, hr151⟩ hrbx1 hrsi1 hrdx1 hh2⟩
  -- The probe, ended by an `EMPTY` group.
  refine (group_loop hp hA.probe (s.hm.t.mask + 1) (foldHash p &&& s.hm.t.mask) 0 st1 hpc1
    (SameOn.refl _) ?_ ?_ (hasEmpty_of_gen H.inv.held.full.linksGen (foldHash p))).mono
    fun st2 h2 ↦ ?_
  · rw [hrcx1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ProverAsm.Model.Segments.RawTable.foldHash_lt p)]
  · rw [hrdi1]; rfl
  · rcases h2 with ⟨I, hI, hpc2, hs2, hr8, hr9⟩ | ⟨hI, hpc2, hs2, hr10⟩
    · exact .inl ⟨hpc2, s, th, I, rfl, hA.of_same hP hs2, hI, hr8, hr9⟩
    · exact .inr ⟨hpc2, s, th, rfl, hA.of_same hP hs2, hI, hr10⟩

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
