module

public import ProverX64V3Clmul.Execute.Links.Values
public import ProverX64V3Clmul.Execute.Links.Probe
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Link.Acc

/-!
# `link` under a run (x86-64): the links' probe on the machine

`GAcc`, `PAcc`: the frame, `self`, the groups of a table's control bytes and its full buckets are the run's.
`group_loop`: from a group of the probe (`grp`) for the key `c` in the table `t` (its control bytes at RAX, the mask in RCX), RSI the position before the mask and RDX
the stride, the machine reaches the hit at `RawTable.probe`'s bucket, `bR` its end, or the miss where `probe` finds nothing. Memory, RSP, R14 and the registers of
`Lay.pk` are kept. The probe ends because a group of the sequence holds an `EMPTY` byte.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Link

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime (WordAt RunCfg)
open ProverAsm.Model.Segments (RawTable foldHash h2)
open ProverX64V3Clmul.Execute.Links
open ProverX64V3Clmul.Pool.Fixups (vbyte H2At BitInv bitInv_hit bitInv_next bitInv_none
  bitInv_start ctz_spec load0_eval wordAt_lt and_mask_mod)
open ProverX64V3Clmul.Execute.WalkMem.Spread (stepPos)
open ProverX64V3Clmul.Execute.SegRun (linkBucket)

@[expose] public section

/-- **The frame, `self` and the groups of the control bytes at `ctrl` are the run's**, the groups to read in memory `d`. -/
structure GAcc [Host] (E : RunCfg) (F a : BitVec 64) (sz : Nat) (ctrl : BitVec 64) (mask : Nat) (d : DataMem) : Prop where
  ok : E.Ok
  frame : Owns E (InRange F frameBytes)
  self : Owns E (InRange a sz)
  grp : ∀ pos ≤ mask, ∀ i < 16, E.Rd d (ctrl + BitVec.ofNat 64 pos + BitVec.ofNat 64 i)

/-- **The full buckets too.** -/
structure PAcc [Host] (E : RunCfg) (L : Lay) (F a ctrl : BitVec 64) (t : RawTable (List Nat)) (d : DataMem) : Prop extends GAcc E F a L.sz ctrl t.mask d where
  key : ∀ I ≤ t.mask, (t.ctrl I).toNat < 0x80 → ∀ i < 32, E.Rd d (linkBucket ctrl I + BitVec.ofNat 64 i)

end

public section

variable {L : Lay} {F a ctrl : BitVec 64} {t : RawTable (List Nat)} {c : Nat} {st0 st : MachineData}

variable [Host] {E : RunCfg} {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat}

/-- **A group's matching bytes** (`cmp`): from the mask `R` of `BitInv` in RDI, `bR` the end of its
lowest byte's bucket, the machine reaches the hit at `find?`'s byte, or, the group holding no hit,
the miss at an `EMPTY` byte or the next group (RSI at `16 + RDX + pos`, RDX 16 up). -/
theorem bit_loop (hp : Placed code k) (W : Walks code jt cuts L) (hA : ProbeAt L F a ctrl t c st0) (Q : PAcc E L F a ctrl t st0.dmem)
    {pos : Nat} (hpos : pos ≤ t.mask) {D : BitVec 64} :
    ∀ n R j0 (st : MachineState), 16 - j0 < n → st.pc = Host.addrOf (k + L.cmp) →
      SameX L st0 st.data → reg st.data .rsi = BitVec.ofNat 64 pos → reg st.data .rdx = D →
      reg st.data .rdi = BitVec.ofNat 64 R →
      reg st.data L.bR = ctrl - BitVec.ofNat 64
        (32 * ((pos + (BitVec.ofNat 32 R).ctz.toNat) &&& t.mask)) →
      R ≠ 0 → R < 2 ^ 16 → BitInv t c pos R j0 →
      GrpIn (st.data.zmms.get512 .mm2) t.ctrl pos →
      Eventually E.tr (fun st' ↦
        (∃ j, (List.range 16).find? (t.hit c pos) = some j ∧
          Hit L k ctrl st0 ((pos + j) &&& t.mask) st') ∨
        ((List.range 16).find? (t.hit c pos) = none ∧
          ((HasEmpty t.ctrl pos ∧ Miss L k st0 st') ∨
           (¬ HasEmpty t.ctrl pos ∧ st'.pc = Host.addrOf (k + L.grp) ∧ SameX L st0 st'.data ∧
            reg st'.data .rsi = 16#64 + (D + BitVec.ofNat 64 pos) ∧
            reg st'.data .rdx = 16#64 + D)))) st
  | 0, _, _, _, h, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, R, j0, st, hn, hpc, hs, hrsi, hrdx, hrdi, hbR, hR0, hR, hinv, hgrp => by
    have hA' := ProbeAt.of_same hA hs
    -- The lowest bit's bucket.
    obtain ⟨hbit, hlow, hb16⟩ := ctz_spec hR hR0
    set b := (BitVec.ofNat 32 R).ctz.toNat with hb
    obtain ⟨hj0b, -, hcb⟩ := hinv.lowest_ge hbit
    set I := (pos + b) &&& t.mask with hI
    have hIm : I ≤ t.mask := Nat.and_le_right
    have hfull : (t.ctrl I).toNat < 0x80 :=
      hA'.fullOf pos hpos b hb16 (by rw [hcb]; exact ProverAsm.Model.Segments.RawTable.h2_lt c)
    obtain ⟨hkr, hkw⟩ := hA'.keyR I hIm hfull
    let env := lenv F a L.sz st.data [(linkBucket ctrl I, 32)] [2]
    have hwf : env.WFRo := lenv_wf hA'.base (by simpa using hkr)
      (fun i hi hro ↦ by simp at hi; subst hi; exact absurd (List.mem_singleton_self 2) hro)
    have hin : OIn E env := lenv_in Q.frame Q.self (.read fun i hi ↦ by rw [hs.mem]; exact Q.key I hIm hfull i hi)
    have hb2 : env.base 2 = linkBucket ctrl I := lenv_base (r := 0) rfl
    have hm : Match env L.bktS st.data := by
      refine match_body (rs := [(linkBucket ctrl I, 32)]) (noSelf := false) ⟨rfl, trivial⟩ hA'.rsp
        (fun _ ↦ hA'.r14) ⟨?_, trivial⟩ trivial trivial trivial
      show reg st.data L.bR = env.base 2 + BitVec.ofInt 64 32
      rw [hbR, hb2]
      exact bucket_alias ctrl I
    have hkey : env.load 2 0 4 = BitVec.ofNat 64 (t.key I) :=
      load0_eval (env := env) (r := 2) (by rw [hb2]; exact hkw)
    have hzK : L.zK.eval env = decide (t.key I = c) :=
      eval_zK hA'.key hkey (by have := wordAt_lt hkw; omega)
    have hzB : zB.eval env = !decide (R &&& (R - 1) = 0) :=
      eval_zB (env := env) hrdi (by omega) hR
    have hone : H2At (env.zmms .mm1) 0xFF := hA'.ones
    refine walk_acc Q.ok hp W.cmp hwf hin (by simp [Lay.cmpE, AllOf, Stop.RetOk]) hpc hm
      ⟨fun S hS st' hm' hc hpc' ↦ ?_, fun S hS st' hm' hc hpc' ↦ ?_,
        fun S hS st' hm' hc hpc' ↦ ?_, fun S hS st' hm' hc hpc' ↦ ?_, trivial⟩
    · -- The hit.
      have O := OkAt.of hm' hS
      simp only [CondsOk, AllOf, hzK, decide_eq_true_eq, and_true] at hc
      have hs2 := leaf_same hwf O hA'.rsp hA'.r14
      refine .done _ (.inl ⟨b, bitInv_hit hinv hbit hlow hc, hpc', hs.toSameR.trans hs2, ?_⟩)
      rw [O.rv (L.bR, .ptr 2 32) (by simp)]
      show env.base 2 + BitVec.ofInt 64 32 = _
      rw [hb2]
      exact (bucket_alias ctrl I).symm
    · -- The next matching byte.
      have O := OkAt.of hm' hS
      simp only [CondsOk, AllOf, hzK, hzB, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not, and_true] at hc
      obtain ⟨hR', hk⟩ := hc
      have hs2 : SameX L st.data st'.data := leaf_sameX hwf O hA'.rsp hA'.r14
        (fun r hr ↦ by simp [hr]) (by simp [Lay.x01]) (by simp [Lay.x01])
      have hlt : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
      have hcl : clrLow.eval env = BitVec.ofNat 64 (R &&& (R - 1)) :=
        eval_clrLow (env := env) hrdi (by omega) hR
      refine bit_loop hp W hA Q hpos n (R &&& (R - 1)) (b + 1) st' (by omega) hpc' (hs.trans hs2)
        ((O.ks .rsi (by simp)).trans hrsi) ((O.ks .rdx (by simp)).trans hrdx)
        ((O.rv (.rdi, clrLow) (by simp)).trans hcl) ?_ hR' hlt (bitInv_next hinv hbit hlow hk)
        fun q hq ↦ ?_
      · refine (O.rv (L.bR, ctzEnd (.reg .rsi) clrLow) (by simp)).trans ?_
        exact eval_ctzEnd (env := env) hA'.rax
          (eval_ctzIdx (P := .reg .rsi) hrsi hcl hA'.rcx hA'.maskLt)
      · exact (vbyte_congr (lanes_of_xL (O.vr (.mm2, xL .mm2) (by simp))) hq).trans (hgrp q hq)
    · -- No hit in the group, an `EMPTY` byte: the miss.
      have O := OkAt.of hm' hS
      obtain ⟨hE, hB, hK, -⟩ := hc
      simp only [hzK, decide_eq_false_iff_not] at hK
      simp only [hzB, Bool.not_eq_false', decide_eq_true_eq] at hB
      have hemp : HasEmpty t.ctrl pos := (eval_empty2 (env := env) hgrp hone hE).1 rfl
      have hinv' := bitInv_next hinv hbit hlow hK
      rw [hB] at hinv'
      exact .done _ (.inr ⟨bitInv_none hinv', .inl ⟨hemp, hpc', hs.toSameR.trans
        (leaf_same hwf O hA'.rsp hA'.r14)⟩⟩)
    · -- No hit in the group, no `EMPTY` byte: the next group.
      have O := OkAt.of hm' hS
      obtain ⟨hE, hB, hK, -⟩ := hc
      simp only [hzK, decide_eq_false_iff_not] at hK
      simp only [hzB, Bool.not_eq_false', decide_eq_true_eq] at hB
      have hnemp : ¬ HasEmpty t.ctrl pos := fun h ↦
        absurd ((eval_empty2 (env := env) hgrp hone hE).2 h) (by decide)
      have hinv' := bitInv_next hinv hbit hlow hK
      rw [hB] at hinv'
      refine .done _ (.inr ⟨bitInv_none hinv', .inr ⟨hnemp, hpc', hs.trans
        (leaf_sameX hwf O hA'.rsp hA'.r14 (fun _ h ↦ h) (by simp [Lay.x01])
          (by simp [Lay.x01])), ?_, ?_⟩⟩)
      · refine (O.rv (.rsi, _) (List.mem_cons_of_mem _ List.mem_cons_self)).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change BitVec.ofNat 64 16 + (reg st.data .rdx + reg st.data .rsi) = _
        rw [hrdx, hrsi]
      · refine (O.rv (.rdx, _) List.mem_cons_self).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change BitVec.ofNat 64 16 + reg st.data .rdx = _
        rw [hrdx]

/-- **The groups** (`grp`): from a group whose position and stride are those of a call of
`RawTable.probe`, a group of whose sequence within the fuel holds an `EMPTY` byte, the machine
reaches the hit at the bucket `probe` finds, or the miss where it finds none. -/
theorem group_loop (hp : Placed code k) (W : Walks code jt cuts L)
    (hA : ProbeAt L F a ctrl t c st0) (Q : PAcc E L F a ctrl t st0.dmem) :
    ∀ fuel pos stride (st : MachineState), st.pc = Host.addrOf (k + L.grp) →
      SameX L st0 st.data → (reg st.data .rsi).toNat &&& t.mask = pos →
      (reg st.data .rdx).toNat = stride % 2 ^ 64 →
      (∃ n < fuel, HasEmpty t.ctrl (stepPos t.mask n pos stride)) →
      Eventually E.tr (fun st' ↦
        (∃ i, t.probe c fuel pos stride = some i ∧ Hit L k ctrl st0 i st') ∨
        (t.probe c fuel pos stride = none ∧ Miss L k st0 st')) st
  | 0, _, _, _, _, _, _, _, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, pos, stride, st, hpc, hs, hpos, hstr, hE => by
    have hA' := ProbeAt.of_same hA hs
    have hposm : pos ≤ t.mask := hpos ▸ Nat.and_le_right
    have hgr := hA'.grpR pos hposm
    let env := lenv F a L.sz st.data [(ctrl + BitVec.ofNat 64 pos, 16)] [2]
    have hwf : env.WFRo := lenv_wf hA'.base (by simpa using hgr)
      (fun i hi hro ↦ by simp at hi; subst hi; exact absurd (List.mem_singleton_self 2) hro)
    have hin : OIn E env := lenv_in Q.frame Q.self (.read fun i hi ↦ by rw [hs.mem]; exact Q.grp pos hposm i hi)
    have hb2 : env.base 2 = ctrl + BitVec.ofNat 64 pos := lenv_base (r := 0) rfl
    have hand : reg st.data .rsi &&& reg st.data .rcx = BitVec.ofNat 64 pos := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hA'.rcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA'.maskLt, hpos,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hposm hA'.maskLt)]
    have hposE : posS.eval env = BitVec.ofNat 64 pos := by
      simp only [posS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      exact hand
    have hm : Match env L.grpS st.data := by
      refine match_body (rs := [(ctrl + BitVec.ofNat 64 pos, 16)]) (noSelf := false)
        ⟨rfl, trivial⟩ hA'.rsp (fun _ ↦ hA'.r14) trivial ⟨?_, trivial⟩ trivial trivial
      show (mkAdd64 (.reg .rax) (mkBin .and .W64 (.reg .rsi) (.reg .rcx))).eval env =
        env.base 2 + BitVec.ofInt 64 0
      rw [eval_mkAdd64, eval_mkBin, ofInt0, hb2]
      show reg st.data .rax + posS.eval env = _
      rw [hA'.rax, hposE]
    -- The group's bytes.
    have hbyte : ∀ j < 16, ProverX64V3Clmul.Pool.Fixups.byteV env grpL j =
        (t.ctrl (pos + j)).toNat := fun j hj ↦ by
      rw [byteV_grpL hj, hb2, ProverAsm.Runtime.add_ofNat_ofNat _ rfl]
      simp only [show env.mem0 = st.data.dmem from rfl]
      rw [hA'.ctrlB (pos + j) (by omega), Option.getD_some]
    have hone : H2At (env.zmms .mm1) 0xFF := hA'.ones
    -- The group's `h2` mask.
    have hbits : ∀ j, ((grpMask.eval env).toNat).testBit j =
        (decide (j < 16) && t.ctrl (pos + j) == h2 (foldHash c)) := fun j ↦ by
      rw [grpMask_testBit]
      by_cases hj : j < 16
      · rw [hbyte j hj, byteV_xL _ hj]
        simp only [show env.zmms .mm0 = st.data.zmms.get512 .mm0 from rfl]
        rw [hA'.h2 j hj, uint8_beq_toNat]
      · simp [hj]
    set R := (grpMask.eval env).toNat with hRdef
    have hinv : BitInv t c pos R 0 := bitInv_start hbits
    have hRlt : R < 2 ^ 16 := grpMask_lt
    have hzX : (zeroOf grpMask).eval env = decide (R = 0) := eval_zeroOf grpMask_lt
    -- The next group, from either walk.
    have hnext : ∀ st' : MachineState, st'.pc = Host.addrOf (k + L.grp) → SameX L st0 st'.data →
        (List.range 16).find? (t.hit c pos) = none → ¬ HasEmpty t.ctrl pos →
        reg st'.data .rsi = 16#64 + (reg st.data .rdx + BitVec.ofNat 64 pos) →
        reg st'.data .rdx = 16#64 + reg st.data .rdx →
        Eventually E.tr (fun st' ↦
          (∃ i, t.probe c (fuel + 1) pos stride = some i ∧ Hit L k ctrl st0 i st') ∨
          (t.probe c (fuel + 1) pos stride = none ∧ Miss L k st0 st')) st' := by
      intro st' hpc' hs' hf hne hrsi' hrdx'
      rw [probe_step hf hne]
      refine group_loop hp W hA Q fuel ((pos + stride + 16) &&& t.mask) (stride + 16) st' hpc' hs'
        ?_ ?_ ?_
      · rw [hrsi']; exact next_pos hA'.maskLt hstr
      · rw [hrdx', BitVec.toNat_add, hstr, BitVec.toNat_ofNat]
        omega
      · obtain ⟨n, hn, hne'⟩ := hE
        rcases n with _ | n
        · exact absurd hne' hne
        · exact ⟨n, by omega, hne'⟩
    refine walk_acc Q.ok hp W.grp hwf hin (by simp [Lay.grpE, AllOf, Stop.RetOk]) hpc hm
      ⟨fun S hS st' hm' hc hpc' ↦ ?_, fun S hS st' hm' hc hpc' ↦ ?_,
        fun S hS st' hm' hc hpc' ↦ ?_, trivial⟩
    · -- No `h2` byte, an `EMPTY` byte: the miss.
      have O := OkAt.of hm' hS
      obtain ⟨hEm, hX, -⟩ := hc
      simp only [hzX, decide_eq_true_eq] at hX
      have hinv0 : BitInv t c pos 0 0 := hX ▸ hinv
      exact .done _ (.inr ⟨probe_miss (bitInv_none hinv0)
        ((eval_empty (env := env) hbyte hone hEm).1 rfl), hpc',
        hs.toSameR.trans (leaf_same hwf O hA'.rsp hA'.r14)⟩)
    · -- No `h2` byte, no `EMPTY` byte: the next group.
      have O := OkAt.of hm' hS
      obtain ⟨hEm, hX, -⟩ := hc
      simp only [hzX, decide_eq_true_eq] at hX
      have hinv0 : BitInv t c pos 0 0 := hX ▸ hinv
      refine hnext st' hpc' (hs.trans (leaf_sameX hwf O hA'.rsp hA'.r14 (fun _ h ↦ h)
        (by simp [Lay.x01]) (by simp [Lay.x01]))) (bitInv_none hinv0)
        (fun h ↦ absurd ((eval_empty (env := env) hbyte hone hEm).2 h) (by decide)) ?_ ?_
      · refine (O.rv (.rsi, _) (List.mem_cons_of_mem _ List.mem_cons_self)).trans ?_
        show BinOp.apply .add .W64 (BitVec.ofNat 64 16)
          (BinOp.apply .add .W64 (reg st.data .rdx) (posS.eval env)) = _
        rw [hposE]
        simp only [BinOp.apply, low_W64, ext_W64]
      · refine (O.rv (.rdx, _) List.mem_cons_self).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rfl
    · -- A matching byte: the scan.
      have O := OkAt.of hm' hS
      obtain ⟨hX, -⟩ := hc
      simp only [hzX, decide_eq_false_iff_not] at hX
      have hs1 : SameX L st.data st'.data := leaf_sameX hwf O hA'.rsp hA'.r14
        (fun r hr ↦ by simp [hr]) (by simp [Lay.x01]) (by simp [Lay.x01])
      have hMR : grpMask.eval env = BitVec.ofNat 64 R := (toNat_ofNat_toNat _).symm
      have hscan := bit_loop hp W hA Q hposm (D := reg st.data .rdx) 17 R 0 st' (by omega) hpc'
        (hs.trans hs1) ((O.rv (.rsi, posS) (by simp)).trans hposE) (O.ks .rdx (by simp))
        ((O.rv (.rdi, grpMask) (by simp)).trans hMR)
        ((O.rv (L.bR, ctzEnd posS grpMask) (by simp)).trans
          (eval_ctzEnd (env := env) hA'.rax (eval_ctzIdx hposE hMR hA'.rcx hA'.maskLt)))
        hX hRlt hinv
        (fun q hq ↦ (vbyte_grpL (O.vr (.mm2, grpL) List.mem_cons_self) hq).trans (hbyte q hq))
      refine hscan.bindR fun st2 h ↦ ?_
      rcases h with ⟨j, hf, hh⟩ | ⟨hf, ⟨hemp, hms⟩ | ⟨hne, hpc2, hs2, hrsi', hrdx'⟩⟩
      · exact .done _ (.inl ⟨(pos + j) &&& t.mask, by simp only [RawTable.probe, hf], hh⟩)
      · exact .done _ (.inr ⟨probe_miss hf hemp, hms⟩)
      · exact hnext st2 hpc2 hs2 hf hne hrsi' hrdx'

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Link
