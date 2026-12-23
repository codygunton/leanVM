module

public import ProverAsm.Bus.X64.Products.RL.B.Step
public import ProverAsm.Bus.X64.Products.RL.CD.StepsD

/-!
# `RL`'s scalar message (part b): the allocations

A call that hands out a block returns to a cut whose first `Vec` (`nNew`) is the new one, guarded by
the call's null pointer or status. The `Vec`s after it are `A`'s under the leaf's ghosts
(`callBlk_keep`); the new one joins them on success (`Owns.alloc`), and on failure its guard drops it.

- The slots' `posix_memalign(1472(%rsp), 128, thr << 7)` (6632 to 6658, `b_posix`): the slots'
  `Vec` `ZTg` (capacity `thr`, ghosts 1160 plus 1159; pointer the word at 1472, 1158; guarded by the
  status, 1161), its size `thr << 7` with no overflow (`ovfP`: `thr` at most `2^57 - 1`) and not `0`
  (`pmOk`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-! ## The slots' size -/

/-- The slots' overflow branch (to `.LBB384_1153`, 8829): their bytes `x << 7` past `2^63 - 128`,
or `x` past `2^57 - 1`. -/
def ovfP (x : Sym) : SBool :=
  .not (.cmp .eq .W8 (.bin .or .W8
    (.bin .merge .W8 (.lit 9223372036854775680) (.ite (.and
      (.not (.cmp .ult .W64 (.bin .shl .W64 x (.lit 7)) (.lit 9223372036854775680)))
      (.not (.cmp .eq .W64 (.bin .shl .W64 x (.lit 7)) (.lit 9223372036854775680)))) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.lit 144115188075855871) (.ite (.and
      (.not (.cmp .ult .W64 x (.lit 144115188075855871)))
      (.not (.cmp .eq .W64 x (.lit 144115188075855871)))) (.lit 1) (.lit 0)))) (.lit 0))

section
variable [Kraken.Labels]

/-- The overflow branch not taken: the slots at most `2^57 - 1`. -/
theorem ovfP_eval {env : Env} {x : Sym} (h : (ovfP x).eval env = false) :
    (x.eval env).toNat ≤ 144115188075855871 := by
  simp only [ovfP, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low, ext, Width.bits] at h
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), CD.setWidth_replaceLow, CD.setWidth_replaceLow] at h
  simp only [BitVec.setWidth_eq] at h
  refine Classical.byContradiction fun hx => ?_
  have hc : ((!(Sym.eval env x).ult 144115188075855871#64) &&
      !(Sym.eval env x == 144115188075855871#64)) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    exact ⟨by rw [BitVec.toNat_ofNat]; omega, fun he => hx (by rw [he]; decide)⟩
  rw [hc] at h
  simp only [ite_true] at h
  split at h <;> revert h <;> decide

/-- `x << 7`. -/
theorem shl7_eval {env : Env} {x : Sym} : (Sym.bin .shl .W64 x (.lit 7)).eval env = x.eval env <<< 7 := by
  simp only [Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  rw [show shiftCount .W64 (BitVec.ofNat 64 7) = 7 by decide]

omit [Kraken.Labels] in
/-- `x << 7` of `x` below `2^57`: `128 x`. -/
theorem shl7_toNat {x : BitVec 64} (h : x.toNat ≤ 144115188075855871) : (x <<< 7).toNat = 128 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

omit [Kraken.Labels] in
theorem cmp_eq32 (x : BitVec 64) : CmpOp.apply .eq .W32 x (BitVec.ofNat 64 0) = true ↔ x.setWidth 32 = 0 := by
  simp [CmpOp.apply, low]

end

/-! ## The check of the slots' call -/

/-- The callee of the call returning to 6658: the status in RAX (1161), the block's address in the
word at 1472 (1158), which it writes. -/
theorem callee_6658 : ∀ t < 3,
    callee t 6658 = { res := [(.rax, 1161)], resM := [(8, 1472, 1158)], clim := [(8, 1472, 1480)] }
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, h => absurd h (by omega)

theorem bsS_6658 (t : Nat) : bsS t 6658 = ZTg :: R2 :: R1 :: VV :: LS := rfl

theorem nNew_6658 : nNew 6658 = 1 := rfl

/-- **The slots' `posix_memalign`** (`l`, a call of tree `t` from `A`): returning to 6658, RSP the
return address's, `out` the word at 1472 (RDI), the alignment 128 (RSI), the bytes `x << 7` (RDX) of
the slots `x` (`ZTg`'s capacity under the leaf's ghosts), the overflow branch not taken (`ovfP`) and
the bytes not `0` (the leaf's branch, `holds`). -/
def pmOk (A B : Cut2) (l : Leaf) : Bool :=
  let σ := σOf (exOf [(.rax, 1161)] [(8, 1472, 1158)]) A B l.S
  let x := ZTg.cap.sub σ
  l.S.reg .rsp == some (.ptr 8 (-8)) && l.S.reg .rdi == some (.ptr 8 1472) &&
    l.S.reg .rsi == some (.lit 128) && l.S.reg .rdx == some (.bin .shl .W64 x (.lit 7)) &&
    l.conds.contains (ovfP x, false) && holds A l.conds (.bin .shl .W64 x (.lit 7), .W64, false)

section
variable [Host] {k t : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **The slots' `posix_memalign`** from a `Plain` cut `A` to `pa t` (6658), part b's facts carried
(`rl_posixMemalign`): the `Vec`s after it but the slots' `A`'s (`callBlk_keep`), the slots' block
`(q, thr << 7)` joining them on a status `0` (`Owns.alloc`); on a failure the guard drops it. The
call's leaf's other facts given (`hp`, `hkeep`, `hex`, `hlim`). -/
theorem b_posix (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpm : PosixMemalignSpec rt Sr) (ht : t < 3) {A B : Cut2} (hAp : Plain A)
    (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) (hBp : Plain B) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XB t T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {Bs : List Cut2} {lv : List Leaf} (hw : walkOk t A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv)
    {lb : Label} (hs : l.stop = .call lb 6658) (hB : Bs.find? (·.i == 6658) = some B)
    (hlb : lb = "posix_memalign") (hok : pmOk A B l = true) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) l.S st1.data) (hc : CondsOk (A.envAt k g st.data) l.conds)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call lb 6658))
    (hp : 26 ≤ pOf (σB t 6658 A B l.S) (exOf (callee t 6658).res (callee t 6658).resM) A B)
    (hkeep : ∀ j, PRG j → (σB t 6658 A B l.S).lookup j = none)
    (hex : ∀ j, PRG j → (exOf (callee t 6658).res (callee t 6658).resM).contains j = false)
    (hlim : ∀ q ∈ limOf l.S, StackLim q = true) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XB t T sc (Blk σ0 m0 T pool wp cell sc a) B.i) g d)
      (gC (σB t 6658 A B l.S) (callee t 6658).res (callee t 6658).resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hp' := walkOk_parts hw
  obtain ⟨hk, hr, -⟩ := limsOk_call hp'.2 hl hs hB
  have hcall := Products.walkOk_call hp'.1 hl hs hB
  have hi : B.i = 6658 := by have h := List.find?_some hB; simpa using h
  have hcb := walkOk_callBlk hw hl hs hB
  rw [hlb, show frees "posix_memalign" = false from rfl, nNew_6658, hi, bsS_6658, List.drop_one,
    List.tail_cons] at hcb
  simp only [σB, callee_6658 t ht] at hp hkeep hex hcb hk hr hcall ⊢
  simp only [callE] at hcall
  simp only [pmOk, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hok
  obtain ⟨⟨⟨⟨⟨hrsp, hrdi⟩, hrsi⟩, hrdx⟩, hov⟩, hnz⟩ := hok
  /- the slots `x` and their bytes `x << 7` -/
  set σs := σOf (exOf [(.rax, 1161)] [(8, 1472, 1158)]) A B l.S with hσs
  set e := A.envAt k g st.data
  have hx := ovfP_eval (mem_of_allOf hc hov)
  have hrdx' : reg st1.data .rdx = (ZTg.cap.sub σs).eval e <<< 7 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx, shl7_eval]
  have hn7 := holds_spec basesOf_envAt hc hnz
  dsimp only at hn7
  rw [shl7_eval] at hn7
  have hx0 : (ZTg.cap.sub σs).eval e ≠ 0 := fun h0 => by
    rw [h0] at hn7; simp [CmpOp.apply, low] at hn7
  have hn0 : 0 < (reg st1.data .rdx).toNat := by
    rw [hrdx', shl7_toNat hx]
    have : 0 < ((ZTg.cap.sub σs).eval e).toNat := by
      rcases Nat.eq_zero_or_pos ((ZTg.cap.sub σs).eval e).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hx0
      · exact h
    omega
  refine rl_posixMemalign hpre hS hSr hpm hAp hAb hBp hA hm hrsp hlb (by rw [hi]; exact hpc) (o := 1472)
    (by decide) hcall hp hk hr hkeep hex (fun q hq => .inl ?_) (by simpa using hrdi)
    ⟨7, by decide, by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]; rfl⟩
    fun σ σ' st2 _ hx' hcl hout => ?_
  · rcases List.mem_append.mp hq with hq | hq
    · exact hlim q hq
    · rw [List.mem_singleton.mp hq]; rfl
  /- the `Vec`s after the call but the slots' -/
  have ho := callBlk_keep basesOf_envAt hc hcb st2.data hx'
  set g' := gC σs [(.rax, 1161)] [(8, 1472, 1158)] e st2.data
  have hcap : ZTg.cap.eval g' = (ZTg.cap.sub σs).eval e := by
    rw [GT.eval_sub]
    exact GT.eval_congr _ fun j hj => gC_gOf (by
      simp only [ZTg, GT.vars, List.mem_append, List.mem_singleton] at hj
      rcases hj with rfl | rfl <;> rfl)
  show Owns _ T sc (blks g' (bsS t B.i)) σ' st2.data.dmem
  rw [hi, bsS_6658]
  show Owns _ T sc (blk g' ZTg ++ blks g' (R2 :: R1 :: VV :: LS)) σ' st2.data.dmem
  rcases hout with ⟨q, hrax, hwq, hlv, hld, hblk⟩ | ⟨hrax, hlv⟩
  · have hptr : g' 1158 = q := by
      show word st2.data.dmem (e.base 8 + BitVec.ofNat 64 1472) = q
      have hrdi' : reg st1.data .rdi = e.base 8 + BitVec.ofNat 64 1472 := by
        rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; rfl
      rw [← hrdi', word_of_usizeAt (usizeAt_of_wordAt hwq q.isLt)]
      simp
    have hz : blk g' ZTg = [(q, (reg st1.data .rdx).toNat)] := by
      have hg : gdG g' ZTg.gd = true := by
        show (CmpOp.apply .eq .W32 (reg st2.data .rax) (BitVec.ofNat 64 0) == true) = true
        rw [(cmp_eq32 _).mpr hrax]; rfl
      unfold blk vblk
      rw [hg, hcap]
      simp only [↓reduceIte, hx0]
      show [(g' 1158, 128 * _)] = _
      rw [hptr, hrdx', shl7_toNat hx]
    rw [hz]
    exact ho.alloc hn0 (hblk hn0) hcl hlv hld fun b hb _ => hb
  · have hz : blk g' ZTg = [] := by
      have hg : gdG g' ZTg.gd = false := by
        show (CmpOp.apply .eq .W32 (reg st2.data .rax) (BitVec.ofNat 64 0) == true) = false
        rw [Bool.eq_false_iff, Ne, beq_iff_eq, cmp_eq32]
        exact hrax
      unfold blk
      rw [hg]; rfl
    rw [hz, List.nil_append]
    exact ho.keep hcl fun b hb => by rw [hlv]; exact hb

end

end

end ProverAsm.Bus.X64.Products.RL.B
