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


/-! ## The new `Vec`s' sizes -/

section
variable [Kraken.Labels]

/-- `x << k`. -/
theorem shl_eval {env : Env} {x : Sym} {k : Nat} (hk : k < 64) :
    (Sym.bin .shl .W64 x (.lit k)).eval env = x.eval env <<< k := by
  simp only [Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, shc64 hk]

omit [Kraken.Labels] in
theorem shl_toNat {x : BitVec 64} {k : Nat} (h : x.toNat * 2 ^ k < 2 ^ 64) : (x <<< k).toNat = x.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

/-- **`allocChk`'s sizes**: `rs`'s bytes are `Y`'s, not `0`, at the leaf's environment `e` (`A`'s
ranges there, the leaf's branch). -/
theorem allocChk_size {t : Nat} {A B : Cut2} {l : Leaf} {rs ra : Reg64} (h : allocChk t A B l rs ra = true)
    {e : Env} (hA : BdOk e.vars (bdS t A.i)) (hc : CondsOk e l.conds) :
    ∃ Y rest j r, bsS t B.i = Y :: rest ∧ l.S.reg rs = some r ∧ Y.gd = some (.var j, .W64, false) ∧
      Y.ptr = .var j ∧ j ∉ Y.cap.vars ∧ (callee t B.i).res = [(.rax, j)] ∧ (callee t B.i).resM = [] ∧
      (callee t B.i).clim = [] ∧ nNew B.i = 1 ∧ B.i ≠ 6371 ∧ l.S.reg ra = some (.lit 8) ∧
      (r.eval e).toNat = Y.sz * ((Y.cap.sub (σOf (exOf [(.rax, j)] []) A B l.S)).eval e).toNat ∧
      0 < (r.eval e).toNat := by
  unfold allocChk at h
  split at h
  · rename_i Y rest r hY hr
    split at h
    · rename_i j j' hg hp
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff, bne_iff_ne, ne_eq,
        decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hjj, hjv⟩, hres⟩, hresM⟩, hcl⟩, hn1⟩, hn6⟩, hrsi⟩, hsz⟩ := h
      subst hjj
      have hR := rng_sound (As := symBd (bdS t A.i)) (fun q hq => by
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        rw [GT.eval_toSym]; exact hA q' hq') hc 4
      have hjv' : j ∉ Y.cap.vars := fun hm => by
        rw [List.contains_iff_mem.mpr hm] at hjv
        exact absurd hjv (by decide)
      refine ⟨Y, rest, j, r, hY, hr, hg, hp, hjv', hres, hresM, hcl, hn1, hn6, hrsi, ?_⟩
      generalize Y.cap.sub (σOf (exOf [(.rax, j)] []) A B l.S) = c at hsz ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsz
      rcases hsz with ⟨⟨⟨h16, rfl⟩, h1⟩, h2⟩ | hsz
      · have hc' := hR c
        rw [shl_eval (by decide), shl_toNat (by unfold InR at hc'; omega), h16]
        unfold InR at hc'
        constructor <;> omega
      · split at hsz
        · rename_i x
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsz
          obtain ⟨⟨⟨h24, rfl⟩, h1⟩, h2⟩ := hsz
          have hx := hR x
          unfold InR at hx
          have hx5 : (x.eval e <<< 5).toNat = (x.eval e).toNat * 32 := shl_toNat (by omega)
          have hm : ((x.eval e <<< 5) * BitVec.ofNat 64 2).toNat = (x.eval e).toNat * 64 := by
            rw [BitVec.toNat_mul, hx5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega)]
            omega
          have h4 : (x.eval e * BitVec.ofNat 64 4).toNat = (x.eval e).toNat * 4 := by
            rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega)]
          simp only [Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, shc64 (by decide : 5 < 64)]
          rw [BitVec.toNat_add, hm, hx5, Nat.mod_eq_of_lt (by omega), h4, h24]
          constructor <;> omega
        · cases hsz
    · cases h
  · cases h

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
        (XB (tB t B.i) T sc (Blk σ0 m0 T pool wp cell sc a) B.i) g d)
      (gC (σB t 6658 A B l.S) (callee t 6658).res (callee t 6658).resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hp' := walkOk_parts hw
  obtain ⟨hk, hr, -⟩ := limsOk_call hp'.2 hl hs hB
  have hcall := Products.walkOk_call hp'.1 hl hs hB
  have hi : B.i = 6658 := by have h := List.find?_some hB; simpa using h
  obtain ⟨hcb, hbd, hvf⟩ := walkOk_callBlk hw hl hs hB
  rw [hlb, show frees "posix_memalign" = false from rfl, nNew_6658, hi, tB_ne (by decide), bsS_6658,
    List.drop_one, List.tail_cons] at hcb
  rw [hi, tB_ne (by decide)] at hbd hvf
  simp only [σB, callee_6658 t ht] at hp hkeep hex hcb hbd hvf hk hr hcall ⊢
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
  have ho := callBlk_keep basesOf_envAt hc hcb st2.data hx'.1
  set g' := gC σs [(.rax, 1161)] [(8, 1472, 1158)] e st2.data
  have hcap : ZTg.cap.eval g' = (ZTg.cap.sub σs).eval e := by
    rw [GT.eval_sub]
    exact GT.eval_congr _ fun j hj => gC_gOf (by
      simp only [ZTg, GT.vars, List.mem_append, List.mem_singleton] at hj
      rcases hj with rfl | rfl <;> rfl)
  show Owns _ T sc (blks g' (bsS (tB t B.i) B.i)) σ' st2.data.dmem ∧ BdOk g' (bdS (tB t B.i) B.i) ∧ FitOk g' (fS (tB t B.i) B.i)
  rw [hi, tB_ne (by decide)]
  refine ⟨?_, callBnd_sound hbd hx'.2.1 hc st2.data, fitOk_gC hvf hx'.2.2 hx'.2.1 hc st2.data⟩
  rw [bsS_6658]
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

/-- **A leaf's `__rust_alloc`** of the new `Vec` `Y` (`allocChk`) from a `Plain` cut `A` to a
`Plain` cut `B`, part b's facts carried (`rl_rustAlloc`): the `Vec`s after it but `Y` `A`'s
(`callBlk_keep`), `Y`'s block joining them when RAX is not `0` (`Owns.alloc`), else its guard drops
it. The call's leaf's other facts given (`hp`, `hrsp`, `hkeep`, `hex`, `hlim`). -/
theorem b_rustAlloc (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hal : RustAllocSpec rt Sr) {A B : Cut2} (hAp : Plain A)
    (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) (hBp : Plain B) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XB t T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {Bs : List Cut2} {lv : List Leaf} (hw : walkOk t A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv)
    {lb : Label} {n : Nat} (hs : l.stop = .call lb n) (hB : Bs.find? (·.i == n) = some B)
    (hlb : lb = rustAllocLabel) (hok : allocChk t A B l = true) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) l.S st1.data) (hc : CondsOk (A.envAt k g st.data) l.conds)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call lb n))
    (hp : 26 ≤ pOf (σB t n A B l.S) (exOf (callee t n).res (callee t n).resM) A B)
    (hrsp : l.S.reg .rsp = some (.ptr 8 (-8))) (hkeep : ∀ j, PRG j → (σB t n A B l.S).lookup j = none)
    (hex : ∀ j, PRG j → (exOf (callee t n).res (callee t n).resM).contains j = false)
    (hlim : ∀ q ∈ limOf l.S, StackLim q = true) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XB (tB t B.i) T sc (Blk σ0 m0 T pool wp cell sc a) B.i) g d)
      (gC (σB t n A B l.S) (callee t n).res (callee t n).resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hp' := walkOk_parts hw
  obtain ⟨hk, hr, -⟩ := limsOk_call hp'.2 hl hs hB
  have hcall := Products.walkOk_call hp'.1 hl hs hB
  have hi : B.i = n := by have h := List.find?_some hB; simpa using h
  obtain ⟨hcb, hbd, hvf⟩ := walkOk_callBlk hw hl hs hB
  set e := A.envAt k g st.data
  have hbA : BdOk e.vars (bdS t A.i) := by
    obtain ⟨_, -, -, -, hxb⟩ := hA.p.2.rt
    exact hxb.2.1
  obtain ⟨Y, rest, j, r, hY, hrdi, hYg, hYp, hYv, hres, hresM, hcl, hn1, hn6, hrsi, hsz, hpos⟩ :=
    allocChk_size hok hbA hc
  rw [hi] at hY hres hresM hcl hn1 hn6 hbd hvf
  have hcal : callee t n = { res := [(.rax, j)] } := by
    cases hcn : callee t n; rw [hcn] at hres hresM hcl; simp only at hres hresM hcl; rw [hres, hresM, hcl]
  rw [hlb, show frees rustAllocLabel = false from rfl, hn1, hi, tB_ne hn6, hY, List.drop_one,
    List.tail_cons] at hcb
  rw [tB_ne hn6] at hbd hvf
  simp only [σB, hcal] at hp hkeep hex hcb hbd hvf hk hr hcall ⊢
  simp only [callE] at hcall
  have hrdi' : reg st1.data .rdi = r.eval e := hm.regs .rdi _ hrdi
  refine rl_rustAlloc hpre hS hSr hal hAp hAb hBp hA hm hrsp hlb (by rw [hi]; exact hpc) hcall hp hk hr hkeep hex
    (fun q hq => .inl (hlim q hq)) (by rw [hrdi']; exact hpos)
    ⟨3, by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]; rfl⟩ fun σ σ' st2 _ hx hcl' hout => ?_
  have ho := callBlk_keep basesOf_envAt hc hcb st2.data hx.1
  set σs := σOf (exOf [(.rax, j)] []) A B l.S
  set g' := gC σs [(.rax, j)] [] e st2.data
  show Owns _ T sc (blks g' (bsS (tB t B.i) B.i)) σ' st2.data.dmem ∧ BdOk g' (bdS (tB t B.i) B.i) ∧ FitOk g' (fS (tB t B.i) B.i)
  rw [hi, tB_ne hn6]
  refine ⟨?_, callBnd_sound hbd hx.2.1 hc st2.data, fitOk_gC hvf hx.2.2 hx.2.1 hc st2.data⟩
  rw [hY]
  show Owns _ T sc (blk g' Y ++ blks g' rest) σ' st2.data.dmem
  have hcap : Y.cap.eval g' = (Y.cap.sub σs).eval e := by
    rw [GT.eval_sub]
    exact GT.eval_congr _ fun i hi' => gC_gOf (by
      have hne : i ≠ j := fun he => hYv (he ▸ hi')
      simp [exOf, hne])
  have hj : g' j = reg st2.data .rax := by
    show gC σs [(.rax, j)] [] e st2.data j = _
    simp only [gC, List.find?, beq_self_eq_true]
  rcases hout with ⟨h0, hlv⟩ | ⟨h0, hlv, hla, hblk⟩
  · have hz : blk g' Y = [] := by
      unfold blk
      rw [hYg]
      have hg : gdG g' (some (GT.var j, Width.W64, false)) = false := by
        show (CmpOp.apply .eq .W64 (g' j) (BitVec.ofNat 64 0) == false) = false
        rw [hj, h0]; decide
      rw [hg]; rfl
    rw [hz, List.nil_append]
    exact ho.keep hcl' fun b hb => by rw [hlv]; exact hb
  · have hz : blk g' Y = [(reg st2.data .rax, (reg st1.data .rdi).toNat)] := by
      unfold blk
      rw [hYg]
      have hg : gdG g' (some (GT.var j, Width.W64, false)) = true := by
        show (CmpOp.apply .eq .W64 (g' j) (BitVec.ofNat 64 0) == false) = true
        rw [hj]; simpa [CmpOp.apply, low] using h0
      have hc0 : (Y.cap.sub σs).eval e ≠ 0 := fun h0' => by
        rw [h0'] at hsz; simp at hsz; omega
      rw [hg]
      simp only [↓reduceIte, vblk, hYp, GT.eval, hj, hcap, hrdi', hsz, hc0]
    rw [hz]
    exact ho.alloc (by rw [hrdi']; exact hpos) hblk hcl' hlv hla fun b hb _ => hb

/-- **`malloc(n)` between two `Plain` cuts** (`MallocSpec`, the call's label `malloc`), `PR` carried
(`rl_callG`): `n` (RDI) not `0`. After it the part's facts `X'` at `σ'` given its outcome: RAX `0`,
the live blocks as they were; or RAX a new live `Blk` of `n` bytes, the live blocks apart. -/
theorem rl_malloc (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hmal : MallocSpec rt Sr) {A B : Cut2}
    (hAp : Plain A) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) (hBp : Plain B)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) {l : Label} (hl : l = "malloc")
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σs res resM A B p Sy lim [] [] = true) (hp : 26 ≤ p)
    (hkeys : KeepsBase σs = true) (hres : (exOf res resM).all keyOk = true)
    (hkeep : ∀ j, PRG j → σs.lookup j = none) (hex : ∀ j, PRG j → (exOf res resM).contains j = false)
    (hlim : ∀ q ∈ lim, StackLim q = true ∨ q = (24, 0, 1)) (hn : 0 < (reg st1.data .rdi).toNat)
    (hX : ∀ σ σ' (st2 : MachineState), RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data → X σ g st.data →
      CellsKept T sc st.data.dmem st2.data.dmem →
      ((reg st2.data .rax = 0 ∧ σ'.live = σ.live) ∨
        (reg st2.data .rax ≠ 0 ∧ σ'.live = (reg st2.data .rax, (reg st1.data .rdi).toNat) :: σ.live ∧
          LiveDisjoint σ' ∧ Blk σ0 m0 T pool wp cell sc a (reg st2.data .rax, (reg st1.data .rdi).toNat))) →
      X' σ' (gC σs res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gC σs res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  subst hl
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAp.std hm hrsp
  refine rl_callG hpre hS hSr hAp hAb hBp hA hm hrsp hpc hok hp hkeys hres hkeep hex
    (by rw [List.append_nil]; exact hlim) fun σ hrt hlive hpool _ hx => ?_
  refine ⟨_, _, hmal σ, ⟨callee_rtPreM hpre hSr hA.p.1.loc hr hk0 hrt, hm.df.trans hA.p.1.df⟩,
    fun st2 hq => ?_⟩
  obtain ⟨⟨σ', hpost, hσ⟩, hdf⟩ := hq
  rcases hσ with ⟨h0, hlv⟩ | ⟨h0, hh, -, hlv⟩
  · exact ⟨σ', fun _ => False, fun _ => True, hpost, fun _ h => h.elim, fun _ h => h.elim,
      fun b hb _ => by rw [hlv]; exact hb, fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, hdf,
      fun hc => hX σ σ' st2 hrt hx hc (.inl ⟨h0, hlv⟩)⟩
  · exact ⟨σ', fun _ => False, fun _ => True, hpost, fun _ h => h.elim, fun _ h => h.elim,
      fun b hb _ => by rw [hlv]; exact List.mem_cons_of_mem _ hb, fun _ _ _ _ => trivial,
      fun _ _ _ _ _ => trivial, hdf, fun hc => hX σ σ' st2 hrt hx hc (.inr ⟨h0, hlv, hpost.2.2.1.2.1,
        Blk.handed hpre hSr hA.p.1.loc hr hk0 hrt hpool (fun _ h => h.elim) hn hh hpost.2.2.1 hlv hlive⟩)⟩

/-- **A leaf's `malloc(64)`** of a `coarsen`'s first block `MMg` (`mallocChk`) from a `Plain` cut `A`
to a `Plain` cut `B`, part b's facts carried (`rl_malloc`): the `Vec`s after it but `MMg` `A`'s
(`callBlk_keep`), `MMg`'s 64 bytes joining them when RAX is not `0` (`Owns.alloc`), else its guard
drops it. The call's leaf's other facts given (`hp`, `hrsp`, `hkeep`, `hex`, `hlim`). -/
theorem b_malloc (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hmal : MallocSpec rt Sr) {A B : Cut2} (hAp : Plain A)
    (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) (hBp : Plain B) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XB t T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {Bs : List Cut2} {lv : List Leaf} (hw : walkOk t A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv)
    {lb : Label} {n : Nat} (hs : l.stop = .call lb n) (hB : Bs.find? (·.i == n) = some B)
    (hlb : lb = "malloc") (hok : mallocChk t B l = true) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) l.S st1.data) (hc : CondsOk (A.envAt k g st.data) l.conds)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call lb n))
    (hp : 26 ≤ pOf (σB t n A B l.S) (exOf (callee t n).res (callee t n).resM) A B)
    (hrsp : l.S.reg .rsp = some (.ptr 8 (-8))) (hkeep : ∀ j, PRG j → (σB t n A B l.S).lookup j = none)
    (hex : ∀ j, PRG j → (exOf (callee t n).res (callee t n).resM).contains j = false)
    (hlim : ∀ q ∈ limOf l.S, StackLim q = true) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XB (tB t B.i) T sc (Blk σ0 m0 T pool wp cell sc a) B.i) g d)
      (gC (σB t n A B l.S) (callee t n).res (callee t n).resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hp' := walkOk_parts hw
  obtain ⟨hk, hr, -⟩ := limsOk_call hp'.2 hl hs hB
  have hcall := Products.walkOk_call hp'.1 hl hs hB
  have hi : B.i = n := by have h := List.find?_some hB; simpa using h
  obtain ⟨hcb, hbd, hvf⟩ := walkOk_callBlk hw hl hs hB
  simp only [mallocChk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff, bne_iff_ne,
    ne_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hY, hres⟩, hresM⟩, hcl⟩, hn1⟩, hn6⟩, hrdi⟩ := hok
  obtain ⟨rest, hY'⟩ : ∃ rest, bsS t B.i = MMg :: rest := by
    cases h : bsS t B.i with
    | nil => rw [h] at hY; cases hY
    | cons Y rest => rw [h] at hY; cases hY; exact ⟨rest, rfl⟩
  rw [hi] at hY' hres hresM hcl hn1 hn6 hbd hvf
  have hcal : callee t n = { res := [(.rax, 1115)] } := by
    cases hcn : callee t n; rw [hcn] at hres hresM hcl; simp only at hres hresM hcl; rw [hres, hresM, hcl]
  rw [hlb, show frees "malloc" = false from rfl, hn1, hi, tB_ne hn6, hY', List.drop_one,
    List.tail_cons] at hcb
  rw [tB_ne hn6] at hbd hvf
  simp only [σB, hcal] at hp hkeep hex hcb hbd hvf hk hr hcall ⊢
  simp only [callE] at hcall
  set e := A.envAt k g st.data
  have hrdi' : reg st1.data .rdi = BitVec.ofNat 64 64 := hm.regs .rdi _ hrdi
  have h64 : (reg st1.data .rdi).toNat = 64 := by rw [hrdi']; rfl
  refine rl_malloc hpre hS hSr hmal hAp hAb hBp hA hm hrsp hlb (by rw [hi]; exact hpc) hcall hp hk hr hkeep hex
    (fun q hq => .inl (hlim q hq)) (by rw [h64]; decide) fun σ σ' st2 _ hx hcl' hout => ?_
  have ho := callBlk_keep basesOf_envAt hc hcb st2.data hx.1
  set σs := σOf (exOf [(.rax, 1115)] []) A B l.S
  set g' := gC σs [(.rax, 1115)] [] e st2.data
  show Owns _ T sc (blks g' (bsS (tB t B.i) B.i)) σ' st2.data.dmem ∧ BdOk g' (bdS (tB t B.i) B.i) ∧ FitOk g' (fS (tB t B.i) B.i)
  rw [hi, tB_ne hn6]
  refine ⟨?_, callBnd_sound hbd hx.2.1 hc st2.data, fitOk_gC hvf hx.2.2 hx.2.1 hc st2.data⟩
  rw [hY']
  show Owns _ T sc (blk g' MMg ++ blks g' rest) σ' st2.data.dmem
  have hj : g' 1115 = reg st2.data .rax := by
    show gC σs [(.rax, 1115)] [] e st2.data 1115 = _
    simp only [gC, List.find?, beq_self_eq_true]
  rcases hout with ⟨h0, hlv⟩ | ⟨h0, hlv, hla, hblk⟩
  · have hz : blk g' MMg = [] := by
      have hg : gdG g' MMg.gd = false := by
        show (CmpOp.apply .eq .W64 (g' 1115) (BitVec.ofNat 64 0) == false) = false
        rw [hj, h0]; decide
      unfold blk
      rw [hg]; rfl
    rw [hz, List.nil_append]
    exact ho.keep hcl' fun b hb => by rw [hlv]; exact hb
  · have hz : blk g' MMg = [(reg st2.data .rax, (reg st1.data .rdi).toNat)] := by
      have hg : gdG g' MMg.gd = true := by
        show (CmpOp.apply .eq .W64 (g' 1115) (BitVec.ofNat 64 0) == false) = true
        rw [hj]; simpa [CmpOp.apply, low] using h0
      unfold blk
      rw [hg, h64]
      show vblk 16 (BitVec.ofNat 64 4) (g' 1115) = _
      rw [hj]
      rfl
    rw [hz]
    exact ho.alloc (by show 0 < (reg st1.data .rdi).toNat; rw [h64]; decide) hblk hcl' hlv hla fun b hb _ => hb

/-- **A leaf's `__rust_realloc`** of a full `Vec` (`reallocChk`) from a `Plain` cut `A` to a `Plain`
cut `B`, part b's facts carried (`rl_rustRealloc`): the old block RDI points to is `A`'s `Vec` of
`16 · cap` bytes, RSI (`callBlk_free`; its bytes below `2^63`, as a live block's); the `Vec`s after
it but the new one `A`'s but the old block; the new block `(RAX, RCX)` joining them in the old one's
place when RAX is not `0` (`Owns.realloc`), else its guard drops it. The call's leaf's other facts
given (`hp`, `hrsp`, `hkeep`, `hex`, `hlim`). -/
theorem b_rustRealloc (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hral : RustReallocSpec rt Sr) {A B : Cut2} (hAp : Plain A)
    (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) (hBp : Plain B) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XB t T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {Bs : List Cut2} {lv : List Leaf} (hw : walkOk t A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv)
    {lb : Label} {n : Nat} (hs : l.stop = .call lb n) (hB : Bs.find? (·.i == n) = some B)
    (hlb : lb = rustReallocLabel) (hok : reallocChk t A B l = true) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) l.S st1.data) (hc : CondsOk (A.envAt k g st.data) l.conds)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call lb n))
    (hp : 26 ≤ pOf (σB t n A B l.S) (exOf (callee t n).res (callee t n).resM) A B)
    (hrsp : l.S.reg .rsp = some (.ptr 8 (-8))) (hkeep : ∀ j, PRG j → (σB t n A B l.S).lookup j = none)
    (hex : ∀ j, PRG j → (exOf (callee t n).res (callee t n).resM).contains j = false)
    (hlim : ∀ q ∈ limOf l.S, StackLim q = true) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XB (tB t B.i) T sc (Blk σ0 m0 T pool wp cell sc a) B.i) g d)
      (gC (σB t n A B l.S) (callee t n).res (callee t n).resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hp' := walkOk_parts hw
  obtain ⟨hk, hr, -⟩ := limsOk_call hp'.2 hl hs hB
  have hcall := Products.walkOk_call hp'.1 hl hs hB
  have hi : B.i = n := by have h := List.find?_some hB; simpa using h
  obtain ⟨hcb, hbd, hvf⟩ := walkOk_callBlk hw hl hs hB
  set e := A.envAt k g st.data
  have hbA : BdOk e.vars (bdS t A.i) := by
    obtain ⟨_, -, -, -, hxb⟩ := hA.p.2.rt
    exact hxb.2.1
  simp only [reallocChk, Bool.and_eq_true] at hok
  obtain ⟨hal, hold⟩ := hok
  obtain ⟨Y, rest, j, r, hY, hrcx, hYg, hYp, hYv, hres, hresM, hcl, hn1, hn6, hrdx, hsz, hpos⟩ :=
    allocChk_size hal hbA hc
  rw [hi] at hY hres hresM hcl hn1 hn6 hbd hvf
  have hcal : callee t n = { res := [(.rax, j)] } := by
    cases hcn : callee t n; rw [hcn] at hres hresM hcl; simp only at hres hresM hcl; rw [hres, hresM, hcl]
  rw [hlb, show frees rustReallocLabel = true from rfl, hn1, hi, tB_ne hn6, hY, List.drop_one,
    List.tail_cons] at hcb
  rw [tB_ne hn6] at hbd hvf
  simp only [σB, hcal] at hp hkeep hex hcb hbd hvf hk hr hcall ⊢
  simp only [callE] at hcall
  obtain ⟨s, x, hs', hx, hmem, hsub⟩ := callBlk_free basesOf_envAt hc hm hcb
  /- the old block: `16 · cap` bytes, RSI `cap << 4` -/
  have hold' : x.sz = 16 ∧ reg st1.data .rsi = x.cap.eval e <<< 4 := by
    rw [hs'] at hold
    cases hsi : l.S.reg .rsi with
    | none => rw [hsi] at hold; cases hold
    | some n0 =>
      rw [hsi] at hold
      simp only [hx, Bool.and_eq_true, beq_iff_eq] at hold
      refine ⟨hold.1, ?_⟩
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hsi, ← normA_eval basesOf_envAt n0, hold.2,
        shl_eval (by decide)]
  have hrsi : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data →
      XB t T sc (Blk σ0 m0 T pool wp cell sc a) A.i σ g st.data →
      (reg st1.data .rsi).toNat = x.sz * (x.cap.eval e).toNat := fun σ hrt hx' => by
    have hlt : x.sz * (x.cap.eval e).toNat < 2 ^ 63 := (hrt.2.1.1.2.2 _ (hx'.1.live _ hmem).1).2.2.2
    rw [hold'.1] at hlt ⊢
    rw [hold'.2, shl_toNat (by show (x.cap.eval e).toNat * 16 < 18446744073709551616; omega)]
    show (x.cap.eval e).toNat * 16 = _
    omega
  have hrcx' : reg st1.data .rcx = r.eval e := hm.regs .rcx _ hrcx
  refine rl_rustRealloc hpre hS hSr hral hAp hAb hBp hA hm hrsp hlb (by rw [hi]; exact hpc) hcall hp hk hr hkeep
    hex (fun q hq => .inl (hlim q hq)) (by rw [hrcx']; exact hpos)
    ⟨3, by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]; rfl⟩
    (fun σ hrt hx' => by
      rw [hrsi σ hrt hx']
      exact ⟨(hx'.1.live _ hmem).1, (hx'.1.live _ hmem).2, hx'.1.noLine.keep (fun _ _ _ _ => rfl) fun b hb => by
        rw [List.mem_singleton.mp hb]; exact hmem⟩)
    fun σ σ' st2 hrt hx' hcl' hout => ?_
  rw [hrsi σ hrt hx'] at hout
  set σs := σOf (exOf [(.rax, j)] []) A B l.S
  set g' := gC σs [(.rax, j)] [] e st2.data
  show Owns _ T sc (blks g' (bsS (tB t B.i) B.i)) σ' st2.data.dmem ∧ BdOk g' (bdS (tB t B.i) B.i) ∧ FitOk g' (fS (tB t B.i) B.i)
  rw [hi, tB_ne hn6]
  refine ⟨?_, callBnd_sound hbd hx'.2.1 hc st2.data, fitOk_gC hvf hx'.2.2 hx'.2.1 hc st2.data⟩
  rw [hY]
  show Owns _ T sc (blk g' Y ++ blks g' rest) σ' st2.data.dmem
  have hcap : Y.cap.eval g' = (Y.cap.sub σs).eval e := by
    rw [GT.eval_sub]
    exact GT.eval_congr _ fun i hi' => gC_gOf (by
      have hne : i ≠ j := fun he => hYv (he ▸ hi')
      simp [exOf, hne])
  have hj : g' j = reg st2.data .rax := by
    show gC σs [(.rax, j)] [] e st2.data j = _
    simp only [gC, List.find?, beq_self_eq_true]
  rcases hout with ⟨h0, hlv⟩ | ⟨h0, hlv, hla, hblk⟩
  · have hz : blk g' Y = [] := by
      unfold blk
      rw [hYg]
      have hg : gdG g' (some (GT.var j, Width.W64, false)) = false := by
        show (CmpOp.apply .eq .W64 (g' j) (BitVec.ofNat 64 0) == false) = false
        rw [hj, h0]; decide
      rw [hg]; rfl
    rw [hz, List.nil_append]
    exact Owns.subperm ((hx'.1.keep hcl' fun b hb => by rw [hlv]; exact hb).sub (List.erase_sublist ..))
      (hsub st2.data)
  · have hz : blk g' Y = [(reg st2.data .rax, (reg st1.data .rcx).toNat)] := by
      unfold blk
      rw [hYg]
      have hg : gdG g' (some (GT.var j, Width.W64, false)) = true := by
        show (CmpOp.apply .eq .W64 (g' j) (BitVec.ofNat 64 0) == false) = true
        rw [hj]; simpa [CmpOp.apply, low] using h0
      have hc0 : (Y.cap.sub σs).eval e ≠ 0 := fun h0' => by
        rw [h0'] at hsz; simp at hsz; omega
      rw [hg]
      simp only [↓reduceIte, vblk, hYp, GT.eval, hj, hcap, hrcx', hsz, hc0]
    rw [hz]
    exact Owns.subperm (hx'.1.realloc hmem (by rw [hrcx']; exact hpos) hblk hcl' hlv hla)
      ((List.subperm_cons _).mpr (hsub st2.data))

/-- **A walk of tree `t` between `Plain` cuts writing only the stack** (`plainOk`): from `A` with
`PR` and part b's facts, at a cut of `tgts t` with index in `outs` with theirs (the next tree's at
its turn, `tB`) (`b_stack` and `xb_edge` at a cut, `b_free` at a `free`, `b_rustAlloc` at a
`__rust_alloc`), or at a stop. -/
theorem b_plainWalk (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) (hal : RustAllocSpec rt Sr)
    (hmal : MallocSpec rt Sr) (hral : RustReallocSpec rt Sr) {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XB t T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {lv : List Leaf} (hrun : run code jumpTargets (stops t) A.i A.S = some lv)
    (hw : walkOk t A (tgts t) (some lv) = true) {outs : List Nat}
    (hpl : plainOk t A (tgts t) outs (some lv) = true) :
    Eventually (step1 Host.exe) (fun s => (∃ n ∈ outs, ∃ B, (tgts t).find? (·.i == n) = some B ∧
      BAt (tB t B.i) k rt S σ0 T pool wp cell dtpoff sc a m0 B s) ∨ AtStop s) st := by
  obtain ⟨hAp, hAb, hpl⟩ := plainOk_parts hpl
  refine b_walk hp hpre hS hAp.std hA hrun hw (fun _ h => .inr h)
    (fun l hl n B hs hB st' hm hc hpc => ?_) (fun l hl lb n B hs hB st1 hm hc hpc => ?_)
  · have h := hpl l hl
    simp only [plainLeaf, hs, hB, Bool.and_eq_true] at h
    obtain ⟨hst, ⟨⟨hn, hBp⟩, h26⟩, hprg⟩ := h
    have hBp := isPlain_plain hBp
    refine .done _ (.inl ⟨n, List.contains_iff_mem.mp hn, B, hB, _, b_stack hpre hS hAp.std hBp.std hA hw hl
      hs hB hm hpc (fun q hq => List.all_eq_true.mp hst q hq) (fun j hj => prgFree_lookup hprg hj)
      (fun q hq hh => ?_) (fresh2_none (by rw [hBp.length]; exact of_decide_eq_true h26)) (hBp.alias _ _)
      (fun q hq => by rw [hBp.bounds_drop] at hq; exact absurd hq List.not_mem_nil)
      fun σr _ hx hpf => xb_edge hw hl hs hB hc (CellsKept.of_pool hpf) hx⟩)
    rw [hAp.dirty] at hq
    simp only [List.tail_cons, List.mem_singleton] at hq
    subst hq
    exact absurd hh (by decide)
  · have h := hpl l hl
    simp only [plainLeaf, hs, hB, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hst, ⟨⟨⟨⟨⟨hn, hBp⟩, hcl⟩, h26⟩, hrsp⟩, hprg⟩, hex⟩ := h
    have hkeep : ∀ j, PRG j → (σB t n A B l.S).lookup j = none := fun j hj => prgFree_lookup hprg hj
    have hex' : ∀ j, PRG j → (exOf (callee t n).res (callee t n).resM).contains j = false := fun j hj => by
      rw [Bool.eq_false_iff, Ne, List.contains_iff_mem]; exact prgFree_not hex hj
    have hlim := fun q hq => List.all_eq_true.mp hst q hq
    rcases hcl with ((⟨⟨hlb, hn0⟩, hcl⟩ | ⟨hlb, hok⟩) | ⟨hlb, hok⟩) | ⟨hlb, hok⟩
    · exact (b_free hpre hS hSr hfree hAp hAb (isPlain_plain hBp) hA hw hl hs hB hlb hn0
        (List.isEmpty_iff.mp hcl) hm hc hpc (of_decide_eq_true h26) hrsp hkeep hex' hlim).mono
        fun s h => .inl ⟨n, List.contains_iff_mem.mp hn, B, hB, _, h⟩
    · exact (b_rustAlloc hpre hS hSr hal hAp hAb (isPlain_plain hBp) hA hw hl hs hB hlb hok hm hc hpc
        (of_decide_eq_true h26) hrsp hkeep hex' hlim).mono
        fun s h => .inl ⟨n, List.contains_iff_mem.mp hn, B, hB, _, h⟩
    · exact (b_malloc hpre hS hSr hmal hAp hAb (isPlain_plain hBp) hA hw hl hs hB hlb hok hm hc hpc
        (of_decide_eq_true h26) hrsp hkeep hex' hlim).mono
        fun s h => .inl ⟨n, List.contains_iff_mem.mp hn, B, hB, _, h⟩
    · exact (b_rustRealloc hpre hS hSr hral hAp hAb (isPlain_plain hBp) hA hw hl hs hB hlb hok hm hc hpc
        (of_decide_eq_true h26) hrsp hkeep hex' hlim).mono
        fun s h => .inl ⟨n, List.contains_iff_mem.mp hn, B, hB, _, h⟩

end

end

end ProverAsm.Bus.X64.Products.RL.B
