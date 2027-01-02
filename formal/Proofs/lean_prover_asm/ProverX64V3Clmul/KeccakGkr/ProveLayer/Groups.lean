module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.GroupOrder
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.GroupOrder
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# `prove_layer`: the positions, grouped by the digits of their weights (x86-64)

`groups_run`: from directive `328` to `471` (`Groups::new`): the `eq` table is freed, and two blocks have, for each of the `24` digits, where its buckets start and the positions in the buckets' order.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Callees (startsOf)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (keccakBits)

set_option Elab.async false

@[expose] public section

/-! ## The state -/

/-- `Groups::new`'s `order` for the digits `ds`. -/
abbrev ordOf (ds : Nat → Nat) : Nat → Nat := ProverAsm.Model.KeccakGkr.Callees.orderOf ds

/-- **The groups below `d`**: `starts` at `sb`, `order` at `ob`. -/
def GroupsAt (c : LCall) (dm : DataMem) (ob sb : BitVec 64) (d : Nat) : Prop :=
  ∀ g < d, Arr 2 dm (sb + BitVec.ofNat 64 (514 * g)) 257 (startsOf (digF c g)) ∧ Arr 2 dm (ob + BitVec.ofNat 64 (3200 * g)) 1600 (ordOf (digF c g))

/-- The bytes of the groups. -/
def GrpD (ob sb : BitVec 64) (q : BitVec 64) : Prop := InRange sb 12336 q ∨ InRange ob 76800 q

/-- **`d` groups are made**, since the state `s0`: at directive `i`. -/
structure GrpAt [Host] (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (ob sb : BitVec 64) (bl0 : List Region) (σ0 : RtState) (s0 : MachineState) (i d : Nat) (σ : RtState) (st : MachineState) : Prop where
  at_ : AtL k c lines ((sb, 12336) :: (ob, 76800) :: bl0) c.sp c.pf c.h.proof σ i st
  ke : Ke c [] [(0, 16), (11472, 11986)] (fun _ ↦ False) (GrpD ob sb) σ0 σ s0 st
  r12 : reg st.data .r12 = BitVec.ofNat 64 d
  r15 : reg st.data .r15 = sb + BitVec.ofNat 64 (514 * d + 8)
  done : GroupsAt c st.data.dmem ob sb d
  todo : ∀ g < 24, d ≤ g → Arr 2 st.data.dmem (sb + BitVec.ofNat 64 (514 * g)) 257 (fun _ ↦ 0) ∧ Arr 2 st.data.dmem (ob + BitVec.ofNat 64 (3200 * g)) 1600 fun _ ↦ 0

/-- The words that `328` to `471` write in the frame. -/
def Wgr (c : LCall) (T : Nat) (ob sb wt : BitVec 64) : List (Nat × BitVec 64) := [(80, ob), (48, sb), (336, 1600#64), (1088, c.wb.1), (2448, BitVec.ofNat 64 T), (2456, wt), (2464, BitVec.ofNat 64 T)]

/-- **At `471`**. -/
structure At471 [Host] (k : Nat) (c : LCall) (P d : Nat) (rounds wt ob sb : BitVec 64) (lines : Nat → BitVec 64 × Nat) (σc : RtState) (st : MachineState) : Prop where
  at_ : AtL k c lines [(sb, 12336), (ob, 76800), (wt, 24 * (2 * heldOf c.w.written (2 ^ (P - 5)))), (rounds, 16)] c.sp c.pf c.h.proof σc 471 st
  words : FWs c st.data.dmem (Wgr c (2 * heldOf c.w.written (2 ^ (P - 5))) ob sb wt ++ (Wtw c ++ (W132 c P rounds 0).drop 4))
  rounds : RoundsAt d st.data.dmem rounds
  weights : EsF st.data.dmem wt (2 * heldOf c.w.written (2 ^ (P - 5))) (taskW (eqF c) c.w.written (2 ^ (P - 5)))
  groups : GroupsAt c st.data.dmem ob sb 24

/-! ## The walks -/

def gtS (f : Label) : SState := vS [8] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label f⟩] [] [(.label (f ++ "@GOTPCREL"), 1, 0)]
def nullD : List (SBool × Bool) := [(.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0), true)]

def gpA : SState := vS [8] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label "free"⟩, ⟨0, 11472, 8, .var 0⟩] [] [(.label "free@GOTPCREL", 1, 0)]
def toGpA : To where
  stop := .call "free" 337
  rsp := 8
  regs := [(.rdi, .reg .r14)]
  words := [(0, 2448, .reg .rdi), (0, 2456, .reg .r15), (0, 2464, .reg .r13)]
  fr := [(2448, 2472)]
def gpB : SState := vS [8, 456] [1, 2] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label "calloc"⟩, ⟨0, 48, 8, .ptr 2 0⟩, ⟨2, 32, 8, .var 0⟩, ⟨2, 40, 8, .lit 1600⟩] [] [(.label "calloc@GOTPCREL", 1, 0)]
def toGpB : To where
  stop := .call "calloc" 346
  rsp := 8
  regs := [(.rdi, .lit 76800), (.rsi, .lit 1), (.rbx, .lit 1600)]
  words := [(0, 1088, .var 0)]
  fr := [(1088, 1096)]
def toGpC : To where
  stop := .call "calloc" 352
  rsp := 8
  regs := [(.rdi, .lit 12336), (.rsi, .lit 1), (.rbx, .reg .rbx)]
  words := [(0, 80, .reg .rax)]
  fr := [(80, 88)]
def gpD : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16), (.rbx, .lit 1600)] [⟨0, 1088, 8, .var 0⟩] [] []))
def toGpD : To where
  stop := .at 365
  regs := [(.r12, .lit 0), (.r15, .bin .add .W64 (.reg .rax) (.lit 8))]
  words := [(0, 176, .bin .add .W64 (.lit 40) (.var 0)), (0, 336, .lit 1600), (0, 48, .reg .rax)]
  fr := [(48, 56), (176, 184), (336, 344)]
def toGpE : To where
  stop := .call "malloc" 368
  rsp := 8
  regs := same [.r12, .r15] ++ [(.rdi, .lit 12800)]
def gpF : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [⟨0, 80, 8, .var 0⟩, ⟨0, 48, 8, .var 1⟩, ⟨0, 176, 8, .var 2⟩] [] []))
def f514 : Sym := .bin .add .W64 (.bin .shl .W64 (.reg .r12) (.lit 9)) (.bin .mul .W64 (.reg .r12) (.lit 2))
def toGpF : To where
  stop := .at 385
  regs := same [.r15] ++ [(.rax, .bin .shr .W64 (.reg .r12) (.lit 3)), (.rbx, .bin .add .W64 (.reg .r12) (.lit 1)), (.rcx, .lit 1), (.rdx, .var 2), (.rsi, .bin .add .W64 (.var 1) f514),
    (.r12, .bin .and .W32 (.bin .shl .W32 (.reg .r12) (.lit 3)) (.lit 56)), (.r13, .reg .rax), (.r14, .bin .add .W64 (.var 0) (.bin .mul .W64 (.reg .r12) (.lit 3200)))]
def toGpG : To where
  stop := .call "free" 467
  rsp := 8
  regs := same [.rbx, .r15] ++ [(.rdi, .reg .r13)]
def toGpH (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := [(.r12, .reg .rbx), (.r15, .bin .add .W64 (.lit 514) (.reg .r15))]
  conds := [(.not (.cmp .eq .W64 (.reg .rbx) (.lit 24)), b)]

end

public section

sym_walk kgpA := run Row.layerCode jumpTargets [337] 328 gpA
sym_walk kgpB := run Row.layerCode jumpTargets [] 337 gpB
sym_walk kgpC := run Row.layerCode jumpTargets [10499] 346 (gtS "calloc")
sym_walk kgpD := run Row.layerCode jumpTargets [365, 9943, 10504] 352 gpD
sym_walk kgpE := run Row.layerCode jumpTargets [] 365 (gtS "malloc")
sym_walk kgpF := run Row.layerCode jumpTargets [385, 10376] 368 gpF
sym_walk kgpG := run Row.layerCode jumpTargets [] 465 (gtS "free")
sym_walk kgpH := run Row.layerCode jumpTargets [365, 471] 467 cpT
sym_walk krf346 := run Row.layerCode jumpTargets [] 346 rf51
sym_walk krf352 := run Row.layerCode jumpTargets [] 352 rf51
sym_walk krf368 := run Row.layerCode jumpTargets [] 368 rf51

theorem okgpA : ∃ lv, run Row.layerCode jumpTargets [337] 328 gpA = some lv ∧ lv.all (fun lf ↦ deadLf [(.cmp .eq .W64 (.var 0) (.lit 0), true)] lf || [toGpA].any (·.ok lf)) = true := ⟨_, kgpA, by heavy_decide⟩
theorem okgpB : ∃ lv, run Row.layerCode jumpTargets [] 337 gpB = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toGpB].any (·.ok lf)) = true := ⟨_, kgpB, by heavy_decide⟩
theorem okgpC : ∃ lv, run Row.layerCode jumpTargets [10499] 346 (gtS "calloc") = some lv ∧ lv.all (fun lf ↦ deadLf nullD lf || [toGpC].any (·.ok lf)) = true := ⟨_, kgpC, by heavy_decide⟩
theorem okgpD : ∃ lv, run Row.layerCode jumpTargets [365, 9943, 10504] 352 gpD = some lv ∧ lv.all (fun lf ↦ deadLf nullD lf || [toGpD].any (·.ok lf)) = true := ⟨_, kgpD, by heavy_decide⟩
theorem okgpE : ∃ lv, run Row.layerCode jumpTargets [] 365 (gtS "malloc") = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toGpE].any (·.ok lf)) = true := ⟨_, kgpE, by heavy_decide⟩
theorem okgpF : ∃ lv, run Row.layerCode jumpTargets [385, 10376] 368 gpF = some lv ∧ lv.all (fun lf ↦ deadLf nullD lf || [toGpF].any (·.ok lf)) = true := ⟨_, kgpF, by heavy_decide⟩
theorem okgpG : ∃ lv, run Row.layerCode jumpTargets [] 465 (gtS "free") = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toGpG].any (·.ok lf)) = true := ⟨_, kgpG, by heavy_decide⟩
theorem okgpH : ∃ lv, run Row.layerCode jumpTargets [365, 471] 467 cpT = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toGpH 365 true, toGpH 471 false].any (·.ok lf)) = true := ⟨_, kgpH, by heavy_decide⟩
theorem okrf346 : ∃ lv, run Row.layerCode jumpTargets [] 346 rf51 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10503 2].any (·.ok lf)) = true := ⟨_, krf346, by heavy_decide⟩
theorem okrf352 : ∃ lv, run Row.layerCode jumpTargets [] 352 rf51 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10508 2].any (·.ok lf)) = true := ⟨_, krf352, by heavy_decide⟩
theorem okrf368 : ∃ lv, run Row.layerCode jumpTargets [] 368 rf51 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10380 8].any (·.ok lf)) = true := ⟨_, krf368, by heavy_decide⟩

theorem call345 : (345, some "calloc@GOTPCREL") ∈ callsIn Row.layerCode 0 Row.layerCode.length := by decide +kernel
theorem call351 : (351, some "calloc@GOTPCREL") ∈ callsIn Row.layerCode 0 Row.layerCode.length := by decide +kernel
theorem call367 : (367, some "malloc@GOTPCREL") ∈ callsIn Row.layerCode 0 Row.layerCode.length := by decide +kernel

/-! ## The numbers of a group -/

theorem n76800 : (76800#64).toNat * (1#64).toNat = 76800 := by decide +kernel
theorem n12336 : (12336#64).toNat * (1#64).toNat = 12336 := by decide +kernel

theorem grp_nums : ∀ d < 24, BinOp.apply .shr .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (d / 8) ∧
    BinOp.apply .and .W32 (BinOp.apply .shl .W32 (BitVec.ofNat 64 d) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 56) = BitVec.ofNat 64 (8 * (d % 8)) ∧
      BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 9)) (BinOp.apply .mul .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (514 * d) := by decide +kernel

/-- Two rows of a block are apart. -/
theorem row_off {p q : BitVec 64} {w a b n : Nat} (hw : p.toNat + w * n ≤ 2 ^ 64) (ha : a < n) (hb : b < n) (hne : a ≠ b) (hq : InRange (p + BitVec.ofNat 64 (w * a)) w q) : ¬InRange (p + BitVec.ofNat 64 (w * b)) w q := by
  have h1 := mul_slot (w := w) ha
  have h2 := mul_slot (w := w) hb
  obtain ⟨t, ht, rfl⟩ := eq_add_of_inRange hq
  rw [Prove.add_add_ofNat]
  refine not_part ?_ (by omega) (by omega)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := mul_slot (w := w) h; omega
  · have := mul_slot (w := w) h; omega

theorem apart_ne {b b' : Region} (h : Apart b.1 b.2 b'.1 b'.2) (h0 : 0 < b.2) : b ≠ b' := by
  rintro rfl
  unfold Apart at h
  omega

/-- A zeroed block's words. -/
theorem arr_zero {d : DataMem} {b : BitVec 64} {m u n : Nat} (h : BytesAt d b (List.replicate m 0)) (hn : u + 2 * n ≤ m) : Arr 2 d (b + BitVec.ofNat 64 u) n fun _ ↦ 0 := fun i hi ↦ by
  refine wordAt_of_digits (show 0 < 256 ^ 2 by decide) fun t ht ↦ ?_
  have := h (u + (2 * i + t)) (by rw [List.length_replicate]; omega)
  rw [Prove.add_add_ofNat, Prove.add_add_ofNat, this, List.getElem_replicate]
  simp

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σ0 σ1 : RtState} {s0 s1 : MachineState} {rs : List Reg64} {dr : List (Nat × Nat)} {G D : BitVec 64 → Prop}

/-- Less of what a stretch takes and writes: what the caller's bytes are not. -/
theorem Ke.wk {G' D' : BitVec 64 → Prop} (h : Ke c rs dr G D σ0 σ1 s0 s1) (hG : ∀ q, Keep c σ0 s0.data.dmem q → G q → G' q) (hD : ∀ q, Keep c σ0 s0.data.dmem q → D q → D' q) : Ke c rs dr G' D' σ0 σ1 s0 s1 :=
  ⟨h.regs, h.lst.sub fun q hq ↦ ⟨hq.1, fun h' ↦ hq.2.1 (hG q hq.1 h'), fun h' ↦ hq.2.2 (hD q hq.1 h')⟩⟩

/-- An array in a block that a stretch leaves. -/
theorem Ke.arr (K : Ke c rs dr G D σ0 σ1 s0 s1) (he : LEntry c) (R : LRun c lines bl sp' pf' pv σ0 s0.data) {b : Region} (hb : b ∈ bl) {p : BitVec 64} {n w m : Nat} {f : Nat → Nat} (hs : Sub b p n) (hn : w * m ≤ n) (h : Arr w s0.data.dmem p m f)
    (ho : ∀ q, InRange p n q → ¬G q ∧ ¬D q) : Arr w s1.data.dmem p m f := h.agree fun j hj ↦ by
  have hq := hs.at (j := j) (by omega) (R.block_reg he hb).2.2.1
  have hw : b.1.toNat + b.2 ≤ 2 ^ 64 := (R.block_reg he hb).2.2.1
  obtain ⟨u, -, hu⟩ := hs
  have := ho _ (inRange_of_lt p (show j < n by omega))
  exact R.block_keep he hb K.lst hq this.1 this.2

/-- A stretch's ranges, wider. -/
theorem Ke.into {dr' : List (Nat × Nat)} {G' D' : BitVec 64 → Prop} (h : Ke c rs dr G D σ0 σ1 s0 s1) (hl : (0, 16) ∈ dr') (hd : ∀ ab ∈ dr, ∃ ab' ∈ dr', ab'.1 ≤ ab.1 ∧ ab.2 ≤ ab'.2) (hG : ∀ q, G q → G' q) (hD : ∀ q, D q → D' q) :
    Ke c [] dr' G' D' σ0 σ1 s0 s1 := (h.cover hl hd).mono (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ h) hG hD

end

/-- The ranges of the frame that a group writes. -/
theorem drG_cover {dr : List (Nat × Nat)} (h : (dr.all fun ab ↦ decide (ab.2 ≤ 16) || (decide (11472 ≤ ab.1) && decide (ab.2 ≤ 11986))) = true) : ∀ ab ∈ dr, ∃ ab' ∈ [(0, 16), (11472, 11986)], ab'.1 ≤ ab.1 ∧ ab.2 ≤ ab'.2 := fun ab hab ↦ by
  have := List.all_eq_true.mp h ab hab
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with h | h
  · exact ⟨(0, 16), by simp, Nat.zero_le _, h⟩
  · exact ⟨(11472, 11986), by simp, h⟩

section
variable [Host] {k S : Nat} {c : LCall} {P d₀ : Nat} {lines : Nat → BitVec 64 × Nat} {bl0 : List Region} {σ0 σ : RtState} {s0 st : MachineState} {ob sb : BitVec 64}

/-- No step is a stretch. -/
theorem Ke.start {bl : List Region} {i : Nat} (he : LEntry c) {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} (H : AtL k c lines bl sp' pf' pv σ i st) (rs : List Reg64) {dr : List (Nat × Nat)} {D : BitVec 64 → Prop} (h : (0, 16) ∈ dr) :
    Ke c rs dr (fun _ ↦ False) D σ σ st st :=
  ((Ke.refl he H rs).cover h fun _ hab ↦ ⟨(0, 16), h, List.mem_singleton.mp hab ▸ ⟨Nat.le_refl _, Nat.le_refl _⟩⟩).mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h.elim

/-- The frame's words that a group reads. -/
abbrev Wg3 (c : LCall) (ob sb : BitVec 64) : List (Nat × BitVec 64) := [(80, ob), (48, sb), (176, c.wb.1 + BitVec.ofNat 64 40)]

/-- **One group**, from `365`, or an allocation was refused. -/
theorem grp_step (hp : Placed Row.layerCode k) (L : Lib c S) (he : LEntry c) (N : Nums c P d₀) (f0 : FWs c s0.data.dmem (Wg3 c ob sb)) {d : Nat} (hd : d < 24) (Q : GrpAt k c lines ob sb bl0 σ0 s0 365 d σ st) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ σ', GrpAt k c lines ob sb bl0 σ0 s0 (if d + 1 = 24 then 471 else 365) (d + 1) σ' st') st := by
  have H := Q.at_
  have f := Q.ke.fw f0
  have hbs : (sb, 12336) ∈ (sb, 12336) :: (ob, 76800) :: bl0 := List.mem_cons_self ..
  have hbo : (ob, 76800) ∈ (sb, 12336) :: (ob, 76800) :: bl0 := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hws : sb.toNat + 12336 ≤ 2 ^ 64 := (H.run.block_reg he hbs).2.2.1
  have hwo : ob.toNat + 76800 ≤ 2 ^ 64 := (H.run.block_reg he hbo).2.2.1
  have g := H.got he (f := "malloc") (by decide)
  -- the buffer of the digits
  refine H.go hp he [(gotAddr "malloc", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 368)).toBitVec (known := []) okgpE ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial ⟨got_al "malloc" (r := 1) (by decide) rfl, trivial⟩ trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H (ours0 rfl) (l := "malloc") (j := 368) rfl rfl
  refine H1.malloc L hp he W1.reach (i := 367) (n := 12800) (by rw [W1.reg (r := .rdi) (v := .lit 12800) (by simp [toGpE]) rfl]; rfl) (by decide) call367 (by decide) okrf368 fun st2 σ2 H2 hne K2 hborn _ _ ↦ ?_
  generalize hgr : reg st2.data .rax = gb at H2 hne hborn
  have KA : Ke c [.r12, .r15] ((0, 16) :: toGpE.fr ++ [(0, 16)]) (fun _ ↦ False) (fun _ ↦ False) σ σ2 st st2 := W1.andThen rfl (by simp [toGpE, same]) (K2.ke _)
  have hbg : (gb, 12800) ∈ (gb, 12800) :: (sb, 12336) :: (ob, 76800) :: bl0 := List.mem_cons_self ..
  have hbs2 := List.mem_cons_of_mem (gb, 12800) hbs
  have hbo2 := List.mem_cons_of_mem (gb, 12800) hbo
  have nsg : ((sb, 12336) : Region) ≠ (gb, 12800) := fun h ↦ by have := congrArg Prod.snd h; simp at this
  have nog : ((ob, 76800) : Region) ≠ (gb, 12800) := fun h ↦ by have := congrArg Prod.snd h; simp at this
  have nso : ((sb, 12336) : Region) ≠ (ob, 76800) := fun h ↦ by have := congrArg Prod.snd h; simp at this
  -- the buffer is off the blocks before it
  have hgoff : ∀ b ∈ (sb, 12336) :: (ob, 76800) :: bl0, ∀ q, InRange b.1 b.2 q → ¬InRange gb 12800 q := fun b hb q hq hq' ↦ H1.run.live_off (H1.run.blocks b hb).1 hq (hborn q hq')
  have hgkeep : ∀ q, Keep c σ st.data.dmem q → ¬InRange gb 12800 q := fun q hq hq' ↦ by
    have h1 := (W1.lst.keep q ⟨hq, id, heap0 rfl⟩).2.1
    rcases hborn q hq' with h | h
    · exact hq.2.1 h
    · cases hx : st1.data.dmem.get? q with
      | none => rw [hx] at h1; cases h1
      | some x => rw [hx] at h; cases h
  have r12 := (KA.regs .r12 (by simp)).trans Q.r12
  have r15 := (KA.regs .r15 (by simp)).trans Q.r15
  have f2 : FWs c st2.data.dmem (Wg3 c ob sb) := KA.fw f
  obtain ⟨n1, n2, n3⟩ := grp_nums d hd
  refine H2.goW hp he [] (vals [ob, sb, c.wb.1 + BitVec.ofNat 64 40]) okgpF trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial ⟨f2.get 0 rfl, f2.get 1 rfl, f2.get 2 rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩ ⟨ours0 rfl, trivial⟩
    ⟨fun st3 H3 W3 ↦ ?_, trivial⟩
  · dsimp only
    simp only [ev_cmp, ev_bin, ev_reg, env_reg, ev_lit, and_self_ap, hgr]
    intro h
    exact hne (by simpa [CmpOp.apply, low] using h)
  have K3 : Ke c [.r15] [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σ2 σ2 st2 st3 := W3.kf (by simp [toGpF, same])
  have r15₃ := (K3.regs .r15 (by simp)).trans r15
  have rbx₃ : reg st3.data .rbx = BitVec.ofNat 64 (d + 1) := W3.reg (v := .bin .add .W64 (.reg .r12) (.lit 1)) (by simp [toGpF]) (by ev [r12])
  have rsi₃ : reg st3.data .rsi = sb + BitVec.ofNat 64 (514 * d) := W3.reg (v := .bin .add .W64 (.var 1) f514) (by simp [toGpF]) (by
    simp only [f514, ev_bin, ev_reg, env_reg, ev_lit, r12, n3]
    exact ProverX64V3Clmul.Trace.add_apply _ _)
  have r12₃ : reg st3.data .r12 = BitVec.ofNat 64 (8 * (d % 8)) := W3.reg (v := .bin .and .W32 (.bin .shl .W32 (.reg .r12) (.lit 3)) (.lit 56)) (by simp [toGpF]) (by simp only [ev_bin, ev_reg, env_reg, ev_lit, r12, n2])
  have r13₃ : reg st3.data .r13 = gb := W3.reg (v := .reg .rax) (by simp [toGpF]) hgr
  have r14₃ : reg st3.data .r14 = ob + BitVec.ofNat 64 (3200 * d) := W3.reg (v := .bin .add .W64 (.var 0) (.bin .mul .W64 (.reg .r12) (.lit 3200))) (by simp [toGpF]) (by
    ev [r12]
    rw [ProverX64V3Clmul.Trace.add_apply, Nat.mul_comm])
  have hrS : Sub (sb, 12336) (sb + BitVec.ofNat 64 (514 * d)) 514 := ⟨_, rfl, by show _ ≤ 12336; omega⟩
  have hrO : Sub (ob, 76800) (ob + BitVec.ofNat 64 (3200 * d)) 3200 := ⟨_, rfl, by show _ ≤ 76800; omega⟩
  have inS : ∀ q, InRange (sb + BitVec.ofNat 64 (514 * d)) 514 q → InRange sb 12336 q := fun q hq ↦ inRange_sub hq (by omega)
  have inO : ∀ q, InRange (ob + BitVec.ofNat 64 (3200 * d)) 3200 q → InRange ob 76800 q := fun q hq ↦ inRange_sub hq (by omega)
  -- the three parts are apart
  have oSG : ∀ q, InRange (sb + BitVec.ofNat 64 (514 * d)) 514 q → ¬InRange gb 12800 q := fun q hq ↦ hgoff _ hbs q (inS q hq)
  have oOG : ∀ q, InRange (ob + BitVec.ofNat 64 (3200 * d)) 3200 q → ¬InRange gb 12800 q := fun q hq ↦ hgoff _ hbo q (inO q hq)
  have oOS : ∀ q, InRange (ob + BitVec.ofNat 64 (3200 * d)) 3200 q → ¬InRange (sb + BitVec.ofNat 64 (514 * d)) 514 q := fun q hq hq' ↦ H.run.blk_off he hbs hbo nso (inO q hq) (inS q hq')
  have oGS : ∀ q, InRange gb 12800 q → ¬InRange (sb + BitVec.ofNat 64 (514 * d)) 514 q := fun q hq hq' ↦ oSG q hq' hq
  obtain ⟨z1, z2⟩ := Q.todo d hd (Nat.le_refl _)
  have z1₃ := K3.arr he H2.run hbs2 hrS (by decide) (KA.arr he H.run hbs hrS (by decide) z1 fun _ _ ↦ ⟨id, id⟩) fun _ _ ↦ ⟨id, id⟩
  have z2₃ := K3.arr he H2.run hbo2 hrO (by decide) (KA.arr he H.run hbo hrO (by decide) z2 fun _ _ ↦ ⟨id, id⟩) fun _ _ ↦ ⟨id, id⟩
  -- the digits
  refine (digits_run hp he N hd hbg r12₃ r13₃ 799 0 rfl st3 H3 (Ke.start he H3 _ (by simp))
    (W3.reg (v := .bin .shr .W64 (.reg .r12) (.lit 3)) (by simp [toGpF]) (by simp only [ev_bin, ev_reg, env_reg, ev_lit, r12, n1])) (W3.reg (v := .lit 1) (by simp [toGpF]) rfl) (W3.reg (v := .var 2) (by simp [toGpF]) rfl)
    fun _ h ↦ absurd h (Nat.not_lt_zero _)).bind fun st4 ⟨H4, K4, rax₄, D4⟩ ↦ ?_
  have k4 := fun r h ↦ K4.regs r h
  have z1₄ := K4.arr he H3.run hbs2 hrS (by decide) z1₃ fun q hq ↦ ⟨id, oSG q hq⟩
  have z2₄ := K4.arr he H3.run hbo2 hrO (by decide) z2₃ fun q hq ↦ ⟨id, oOG q hq⟩
  have rsi₄ := (k4 .rsi (by simp [dgR])).trans rsi₃
  have r13₄ := (k4 .r13 (by simp [dgR])).trans r13₃
  have r14₄ := (k4 .r14 (by simp [dgR])).trans r14₃
  have r15₄ := (k4 .r15 (by simp [dgR])).trans r15₃
  have rbx₄ := (k4 .rbx (by simp [dgR])).trans rbx₃
  -- the counts
  refine (counts_run hp he H4 hbg hbs2 nsg hrS (digF_lt c d) D4 r13₄ rsi₄ 799 0 rfl st4 H4 (Ke.start he H4 _ (by simp)) rax₄ z1₄).bind fun st5 ⟨H5, K5, C5⟩ ↦ ?_
  have k5 := fun r h ↦ K5.regs r h
  have z2₅ := K5.arr he H4.run hbo2 hrO (by decide) z2₄ fun q hq ↦ ⟨id, oOS q hq⟩
  have D5 := K5.arr he H4.run hbg (Sub.refl _) (show 8 * 1600 ≤ 12800 by decide) D4 fun q hq ↦ ⟨id, oGS q hq⟩
  have rsi₅ := (k5 .rsi (by simp [cnR])).trans rsi₄
  have r13₅ := (k5 .r13 (by simp [cnR])).trans r13₄
  have r14₅ := (k5 .r14 (by simp [cnR])).trans r14₄
  have r15₅ := (k5 .r15 (by simp [cnR])).trans r15₄
  have rbx₅ := (k5 .rbx (by simp [cnR])).trans rbx₄
  -- their sums
  refine (sums_run hp he H5 hbs2 hrS (by rw [r15₅, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat]) rsi₅ C5).bind fun st6 ⟨H6, K6, S6⟩ ↦ ?_
  have k6 := fun r h ↦ K6.regs r h
  have z2₆ := K6.arr he H5.run hbo2 hrO (by decide) z2₅ fun q hq ↦ ⟨id, oOS q hq⟩
  have D6 := K6.arr he H5.run hbg (Sub.refl _) (show 8 * 1600 ≤ 12800 by decide) D5 fun q hq ↦ ⟨id, oGS q hq⟩
  have rsi₆ := (k6 .rsi (by simp [cnR])).trans rsi₅
  have r13₆ := (k6 .r13 (by simp [cnR])).trans r13₅
  have r14₆ := (k6 .r14 (by simp [cnR])).trans r14₅
  have r15₆ := (k6 .r15 (by simp [cnR])).trans r15₅
  have rbx₆ := (k6 .rbx (by simp [cnR])).trans rbx₅
  -- their copy
  refine (copy_run hp L he H6 hbs2 hrS rsi₆ S6).bind fun st7 ⟨H7, K7, rax₇, rcx₇, N7⟩ ↦ ?_
  have k7 := fun r h ↦ K7.regs r h
  have z2₇ := K7.arr he H6.run hbo2 hrO (by decide) z2₆ fun _ _ ↦ ⟨id, id⟩
  have D7 := K7.arr he H6.run hbg (Sub.refl _) (show 8 * 1600 ≤ 12800 by decide) D6 fun _ _ ↦ ⟨id, id⟩
  have S7 := K7.arr he H6.run hbs2 hrS (by decide) S6 fun _ _ ↦ ⟨id, id⟩
  have r13₇ := (k7 .r13 (by simp [orR])).trans r13₆
  have r14₇ := (k7 .r14 (by simp [orR])).trans r14₆
  have r15₇ := (k7 .r15 (by simp [orR])).trans r15₆
  have rbx₇ := (k7 .rbx (by simp [orR])).trans rbx₆
  -- the order
  refine (order_run hp he H7 hbg hbo2 nog hrO (digF_lt c d) D7 r13₇ r14₇ 799 0 rfl st7 H7 (Ke.start he H7 _ (by simp))
    rax₇ rcx₇ (by rw [show 2 * 0 = 0 from rfl, ordF_zero]; dsimp only; exact N7) (by rw [show 2 * 0 = 0 from rfl, ordF_zero]; dsimp only; exact z2₇)).bind fun st8 ⟨H8, K8, O8⟩ ↦ ?_
  have k8 := fun r h ↦ K8.regs r h
  have S8 := K8.arr he H7.run hbs2 hrS (by decide) S7 fun q hq ↦ ⟨id, fun hq' ↦ oOS q hq' hq⟩
  have r13₈ := (k8 .r13 (by simp [orR])).trans r13₇
  have r15₈ := (k8 .r15 (by simp [orR])).trans r15₇
  have rbx₈ := (k8 .rbx (by simp [orR])).trans rbx₇
  -- the buffer is freed
  have g := H8.got he (f := "free") (by decide)
  refine H8.go hp he [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 467)).toBitVec (known := []) okgpG ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩ trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st9 W9 _ ↦ ?_, trivial⟩
  have H9 := W9.call he H8 (ours0 rfl) (l := "free") (j := 467) rfl rfl
  refine H9.free L he W9.reach (b := (gb, 12800)) ((W9.reg (v := .reg .r13) (by simp [toGpG]) rfl).trans r13₈) hbg (bl' := (sb, 12336) :: (ob, 76800) :: bl0) (List.sublist_cons_self ..)
    (fun h ↦ apart_ne ((List.pairwise_cons.mp H8.run.blApart).1 _ h) (show 0 < 12800 by decide) rfl) fun st10 σ3 H10 K10 _ _ ↦ ?_
  have KF : Ke c [.rbx, .r15] ((0, 16) :: toGpG.fr ++ [(0, 16)]) (InRange gb 12800) (fun _ ↦ False) σ2 σ3 st8 st10 := W9.andThen rfl (by simp [toGpG, same]) (K10.ke _)
  have S10 := KF.arr he H8.run hbs2 hrS (by decide) S8 fun q hq ↦ ⟨oSG q hq, id⟩
  have O10 := KF.arr he H8.run hbo2 hrO (by decide) O8 fun q hq ↦ ⟨oOG q hq, id⟩
  have r15₁₀ := (KF.regs .r15 (by simp)).trans r15₈
  have rbx₁₀ := (KF.regs .rbx (by simp)).trans rbx₈
  have hc0 : (0, 16) ∈ [(0, 16), (11472, 11986)] := List.mem_cons_self ..
  -- to the next group
  have fin : ∀ i b st11, AtL k c lines ((sb, 12336) :: (ob, 76800) :: bl0) c.sp c.pf c.h.proof σ3 i st11 → Went k c lines ((sb, 12336) :: (ob, 76800) :: bl0) c.sp c.pf c.h.proof σ3 (VEnv st10.data c.dc [] [] fun _ ↦ 0) (toGpH i b) st10 st11 →
      GrpAt k c lines ob sb bl0 σ0 s0 i (d + 1) σ3 st11 := fun i b st11 H11 W11 ↦ by
    have K11 : Ke c [] [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σ3 σ3 st10 st11 := W11.kf fun _ h ↦ absurd h List.not_mem_nil
    have KW : Ke c [] [(0, 16), (11472, 11986)] (InRange gb 12800) (fun q ↦ InRange gb 12800 q ∨ InRange (sb + BitVec.ofNat 64 (514 * d)) 514 q ∨ InRange (ob + BitVec.ofNat 64 (3200 * d)) 3200 q) σ σ3 st st11 :=
      (((((((((KA.into hc0 (drG_cover (by decide)) (fun _ h ↦ h.elim) fun _ h ↦ h.elim).tt (K3.into hc0 (drG_cover (by decide)) (fun _ h ↦ h.elim) fun _ h ↦ h.elim)).tt (K4.into hc0 (drG_cover (by decide)) (fun _ h ↦ h.elim) fun _ h ↦ .inl h)).tt
        (K5.into hc0 (drG_cover (by decide)) (fun _ h ↦ h.elim) fun _ h ↦ .inr (.inl h))).tt (K6.into hc0 (drG_cover (by decide)) (fun _ h ↦ h.elim) fun _ h ↦ .inr (.inl h))).tt (K7.into hc0 (drG_cover (by decide)) (fun _ h ↦ h.elim) fun _ h ↦ h.elim)).tt
          (K8.into hc0 (drG_cover (by decide)) (fun _ h ↦ h.elim) fun _ h ↦ .inr (.inr h))).tt (KF.into hc0 (drG_cover (by decide)) (fun _ h ↦ h) fun _ h ↦ h.elim)).tt (K11.into hc0 (drG_cover (by decide)) (fun _ h ↦ h.elim) fun _ h ↦ h.elim))
    -- the rows of the other groups
    have others : ∀ g < 24, g ≠ d → ∀ {f1 f2 : Nat → Nat}, Arr 2 st.data.dmem (sb + BitVec.ofNat 64 (514 * g)) 257 f1 → Arr 2 st.data.dmem (ob + BitVec.ofNat 64 (3200 * g)) 1600 f2 →
        Arr 2 st11.data.dmem (sb + BitVec.ofNat 64 (514 * g)) 257 f1 ∧ Arr 2 st11.data.dmem (ob + BitVec.ofNat 64 (3200 * g)) 1600 f2 := fun g hg hne f1 f2 h1 h2 ↦ by
      have jS : ∀ q, InRange (sb + BitVec.ofNat 64 (514 * g)) 514 q → InRange sb 12336 q := fun q hq ↦ inRange_sub hq (by omega)
      have jO : ∀ q, InRange (ob + BitVec.ofNat 64 (3200 * g)) 3200 q → InRange ob 76800 q := fun q hq ↦ inRange_sub hq (by omega)
      refine ⟨KW.arr he H.run hbs ⟨_, rfl, by show 514 * g + 514 ≤ 12336; omega⟩ (by decide) h1 fun q hq ↦ ⟨hgoff _ hbs q (jS q hq), ?_⟩, KW.arr he H.run hbo ⟨_, rfl, by show 3200 * g + 3200 ≤ 76800; omega⟩ (by decide) h2 fun q hq ↦ ⟨hgoff _ hbo q (jO q hq), ?_⟩⟩
      · rintro (h | h | h)
        · exact hgoff _ hbs q (jS q hq) h
        · exact row_off (n := 24) hws hg hd hne hq h
        · exact H.run.blk_off he hbs hbo nso (inO q h) (jS q hq)
      · rintro (h | h | h)
        · exact hgoff _ hbo q (jO q hq) h
        · exact H.run.blk_off he hbs hbo nso (jO q hq) (inS q h)
        · exact row_off (n := 24) hwo hg hd hne hq h
    have S11 := K11.arr he H10.run hbs hrS (by decide) S10 fun _ _ ↦ ⟨id, id⟩
    have O11 := K11.arr he H10.run hbo hrO (by decide) O10 fun _ _ ↦ ⟨id, id⟩
    refine ⟨H11, Q.ke.tt (KW.wk (fun q hk h ↦ hgkeep q hk h) fun q hk h ↦ ?_), W11.reg (v := .reg .rbx) (by simp [toGpH]) rbx₁₀, W11.reg (v := .bin .add .W64 (.lit 514) (.reg .r15)) (by simp [toGpH]) ?_, fun g hg ↦ ?_, fun g hg hg' ↦ ?_⟩
    · rcases h with h | h | h
      · exact absurd h (hgkeep q hk)
      · exact .inl (inS q h)
      · exact .inr (inO q h)
    · rw [ev_bin, ev_lit, ev_reg, env_reg, r15₁₀, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, Prove.add_add_ofNat]
      congr 2
    · by_cases h : g = d
      · subst h
        exact ⟨S11, O11⟩
      · obtain ⟨h1, h2⟩ := Q.done g (by omega)
        exact others g (by omega) h h1 h2
    · obtain ⟨h1, h2⟩ := Q.todo g hg (by omega)
      exact others g hg (by omega) h1 h2
  have hcond : ∀ i b st11, Went k c lines ((sb, 12336) :: (ob, 76800) :: bl0) c.sp c.pf c.h.proof σ3 (VEnv st10.data c.dc [] [] fun _ ↦ 0) (toGpH i b) st10 st11 → b = !decide (d + 1 = 24) := fun i b st11 W ↦ by
    have := W.conds _ (List.mem_singleton_self _)
    dsimp only at this
    rw [← this, ev_not, ev_cmp, ev_reg, env_reg, rbx₁₀, ev_lit, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
  refine H10.goW hp he [] (fun _ ↦ 0) okgpH trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial trivial ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun st11 H11 W11 ↦ ?_, fun st11 H11 W11 ↦ ?_, trivial⟩
  · have h := hcond _ _ _ W11
    rw [ite_eq_right (by simpa using h)]
    exact .done _ (.inl ⟨σ3, fin _ _ _ H11 W11⟩)
  · have h := hcond _ _ _ W11
    rw [ite_eq_left (by simpa using h)]
    exact .done _ (.inl ⟨σ3, fin _ _ _ H11 W11⟩)

/-- **All groups.** -/
theorem grp_loop (hp : Placed Row.layerCode k) (L : Lib c S) (he : LEntry c) (N : Nums c P d₀) (f0 : FWs c s0.data.dmem (Wg3 c ob sb)) : ∀ m d, m + 1 + d = 24 → ∀ σ st, GrpAt k c lines ob sb bl0 σ0 s0 365 d σ st →
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ σ', GrpAt k c lines ob sb bl0 σ0 s0 471 24 σ' st') st
  | 0, d, hd, σ, st, Q => by
    obtain rfl : d = 23 := by omega
    exact grp_step hp L he N f0 (by decide) Q
  | m + 1, d, hd, σ, st, Q => bindR (grp_step hp L he N f0 (by omega) Q) fun st' ⟨σ', h⟩ _ ↦ by
    rw [ite_eq_right (by omega)] at h
    exact grp_loop hp L he N f0 m (d + 1) (by omega) σ' st' h

variable {σc : RtState} {rounds eqb wt : BitVec 64}

/-- From `328` to `337`: the `eq` table is freed. -/
theorem grp_free (hp : Placed Row.layerCode k) (L : Lib c S) (he : LEntry c) {T : Nat} (hP : P ≤ 51) (H : AtL k c lines [(wt, 24 * T), (eqb, 24 * 2 ^ (P - 4)), (rounds, 16)] c.sp c.pf c.h.proof σc 328 st)
    (fw : FWs c st.data.dmem (Wtw c ++ W132 c P rounds eqb)) (rdi : reg st.data .rdi = BitVec.ofNat 64 T) (r13 : reg st.data .r13 = BitVec.ofNat 64 T) (r14 : reg st.data .r14 = eqb) (r15 : reg st.data .r15 = wt) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', AtL k c lines [(wt, 24 * T), (rounds, 16)] c.sp c.pf c.h.proof σ' 337 st' ∧ FWs c st'.data.dmem ([(2448, BitVec.ofNat 64 T), (2456, wt), (2464, BitVec.ofNat 64 T)] ++ (Wtw c ++ W132 c P rounds eqb)) ∧
      BlSame [(wt, 24 * T), (rounds, 16)] st.data.dmem st'.data.dmem) st := by
  have h2 : 2 ^ (P - 4) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h20 : 0 < 2 ^ (P - 4) := Nat.pow_pos (by decide)
  have hm : (eqb, 24 * 2 ^ (P - 4)) ∈ [(wt, 24 * T), (eqb, 24 * 2 ^ (P - 4)), (rounds, 16)] := by simp
  -- the table is freed
  have g := H.got he (f := "free") (by decide)
  refine H.go hp he [(gotAddr "free", 8)] [1] (vals [BitVec.ofNat 64 (2 ^ (P - 4))]) (Host.addrOf (k + 337)).toBitVec (known := []) okgpA ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, fw.get 3 rfl, trivial⟩ trivial
    ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  · dsimp only; ev []; simp
  have H1 := W1.call he H (ours0 rfl) (l := "free") (j := 337) rfl rfl
  have f1 : FWs c st1.data.dmem ([(2448, BitVec.ofNat 64 T), (2456, wt), (2464, BitVec.ofNat 64 T)] ++ (Wtw c ++ W132 c P rounds eqb)) :=
    (W1.fws [(2448, .reg .rdi, BitVec.ofNat 64 T), (2456, .reg .r15, wt), (2464, .reg .r13, BitVec.ofNat 64 T)] (by simp [toGpA]) ⟨rdi, r15, r13, trivial⟩).append (W1.fwKeep fw)
  have hp3 := List.pairwise_cons.mp H.run.blApart
  have hp2 := List.pairwise_cons.mp hp3.2
  have hnb : ((eqb, 24 * 2 ^ (P - 4)) : Region) ∉ [((wt, 24 * T) : Region), (rounds, 16)] := fun h ↦ by
    rcases List.mem_cons.mp h with h | h
    · exact apart_ne (b := (eqb, 24 * 2 ^ (P - 4))) (Or.symm (hp3.1 _ (List.mem_cons_self ..))) (by show 0 < 24 * _; omega) h
    · exact apart_ne (hp2.1 _ (List.mem_singleton_self _)) (by show 0 < 24 * _; omega) (List.mem_singleton.mp h)
  refine H1.free L he W1.reach (b := (eqb, 24 * 2 ^ (P - 4))) ((W1.reg (v := .reg .r14) (by simp [toGpA]) rfl).trans r14) hm (bl' := [(wt, 24 * T), (rounds, 16)]) (.cons_cons _ (.cons _ (.refl _))) hnb fun st2 σ2 H2 K2 B2 _ ↦ .done _ ⟨σ2, H2, K2.fw f1, (W1.blocks he H.run (by simp) fun _ _ _ _ ↦ heap0 rfl).trans B2⟩

/-- The words that the groups' blocks are made beside. -/
abbrev Wgb (c : LCall) (P T : Nat) (rounds wt : BitVec 64) : List (Nat × BitVec 64) := [(2448, BitVec.ofNat 64 T), (2456, wt), (2464, BitVec.ofNat 64 T)] ++ (Wtw c ++ (W132 c P rounds 0).drop 4)

/-- From `337` to `346`: a block of zeros for `order`. -/
theorem grp_ob (hp : Placed Row.layerCode k) (L : Lib c S) (he : LEntry c) (N : Nums c P d₀) {T : Nat} {st2 : MachineState} {σ2 : RtState} (H2 : AtL k c lines [(wt, 24 * T), (rounds, 16)] c.sp c.pf c.h.proof σ2 337 st2)
    (fca : FWs c st2.data.dmem [(48, c.ca)]) (f2 : FWs c st2.data.dmem (Wgb c P T rounds wt)) :
    Eventually (step1 Host.exe) (OutL k st2 fun st' ↦ ∃ ob σ', AtL k c lines [(ob, 76800), (wt, 24 * T), (rounds, 16)] c.sp c.pf c.h.proof σ' 346 st' ∧ reg st'.data .rax = ob ∧ ob ≠ 0 ∧ reg st'.data .rbx = 1600#64 ∧
      FWs c st'.data.dmem ((1088, c.wb.1) :: Wgb c P T rounds wt) ∧ BytesAt st'.data.dmem ob (List.replicate 76800 0) ∧ BlSame [(wt, 24 * T), (rounds, 16)] st2.data.dmem st'.data.dmem) st2 := by
  obtain ⟨-, -, w1, w2⟩ := H2.run.claim_words he N
  have g := H2.got he (f := "calloc") (by decide)
  refine H2.go hp he [(gotAddr "calloc", 8), (c.ca, 456)] [1, 2] (vals [c.wb.1]) (Host.addrOf (k + 346)).toBitVec (known := []) okgpB ⟨rfl, rfl, trivial⟩ ⟨g.1, H2.run.claim_reg he, trivial⟩ (ap_ro (by simp; omega)) trivial
    ⟨g.2, ptrW (fca.get 0 rfl), w1, w2, trivial⟩ trivial ⟨got_al "calloc" (r := 1) (by decide) rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st3 W3 _ ↦ ?_, trivial⟩
  have H3 := W3.call he H2 (ours0 rfl) (l := "calloc") (j := 346) rfl rfl
  have f3 := (W3.fws [(1088, .var 0, c.wb.1)] (by simp [toGpB]) ⟨rfl, trivial⟩).append (W3.fwKeep f2)
  refine H3.calloc L hp he W3.reach (i := 345) (n := 76800) (by rw [W3.reg (r := .rdi) (v := .lit 76800) (x := 76800#64) (by simp [toGpB]) rfl, W3.reg (r := .rsi) (v := .lit 1) (x := 1#64) (by simp [toGpB]) rfl]; exact n76800) (by decide) call345 (by decide) okrf346
    fun st4 σ4 H4 hne4 K4 Z4 B4 _ ↦ ?_
  refine .done _ (.inl ⟨_, σ4, H4, rfl, hne4, (K4.regs .rbx rfl).trans (W3.reg (v := .lit 1600) (by simp [toGpB]) rfl), K4.fw f3, Z4, (W3.blocks he H2.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl).trans B4⟩)

/-- From `346` to `365`: a block of zeros for `starts`. -/
theorem grp_sb (hp : Placed Row.layerCode k) (L : Lib c S) (he : LEntry c) {T : Nat} {st4 : MachineState} {σ4 : RtState} {ob : BitVec 64} (H4 : AtL k c lines [(ob, 76800), (wt, 24 * T), (rounds, 16)] c.sp c.pf c.h.proof σ4 346 st4)
    (hob : reg st4.data .rax = ob) (hne4 : ob ≠ 0) (rbx4 : reg st4.data .rbx = 1600#64) (f4 : FWs c st4.data.dmem ((1088, c.wb.1) :: Wgb c P T rounds wt)) (Z4 : BytesAt st4.data.dmem ob (List.replicate 76800 0)) :
    Eventually (step1 Host.exe) (OutL k st4 fun st' ↦ ∃ sb σ', GrpAt k c lines ob sb [(wt, 24 * T), (rounds, 16)] σ' st' 365 0 σ' st' ∧
      FWs c st'.data.dmem ([(176, c.wb.1 + BitVec.ofNat 64 40), (336, 1600#64), (48, sb)] ++ ((80, ob) :: (1088, c.wb.1) :: Wgb c P T rounds wt)) ∧ BlSame [(wt, 24 * T), (rounds, 16)] st4.data.dmem st'.data.dmem) st4 := by
  have hnull : ∀ {st : MachineState} {a : BitVec 64} {rs ro vs ret}, reg st.data .rax = a → a ≠ 0 → (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval (VEnv st.data c.dc rs ro vs ret) ≠ true := fun {st a rs ro vs ret} h h0 ↦ by
    simp only [ev_cmp, ev_bin, ev_reg, env_reg, ev_lit, and_self_ap, h]
    intro h
    exact h0 (by simpa [CmpOp.apply, low] using h)
  have g := H4.got he (f := "calloc") (by decide)
  refine H4.go hp he [(gotAddr "calloc", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 352)).toBitVec (known := []) okgpC ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial ⟨got_al "calloc" (r := 1) (by decide) rfl, trivial⟩
    ⟨hnull hob hne4, trivial⟩ ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st5 W5 _ ↦ ?_, trivial⟩
  have H5 := W5.call he H4 (ours0 rfl) (l := "calloc") (j := 352) rfl rfl
  have f5 := (W5.fws [(80, .reg .rax, ob)] (by simp [toGpC]) ⟨hob, trivial⟩).append (W5.fwKeep f4)
  refine H5.calloc L hp he W5.reach (i := 351) (n := 12336) (by rw [W5.reg (r := .rdi) (v := .lit 12336) (x := 12336#64) (by simp [toGpC]) rfl, W5.reg (r := .rsi) (v := .lit 1) (x := 1#64) (by simp [toGpC]) rfl]; exact n12336) (by decide) call351 (by decide) okrf352
    fun st6 σ6 H6 hne6 K6 Z6 B6 R6 ↦ ?_
  have B46 := (W5.blocks he H4.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl).trans B6
  have rbx6 : reg st6.data .rbx = 1600#64 := (K6.regs .rbx rfl).trans (W5.sam rbx4 (by simp [toGpC]))
  have f6 := K6.fw f5
  generalize hsb : reg st6.data .rax = sb at H6 hne6 Z6
  have hbo : (ob, 76800) ∈ [(ob, 76800), (wt, 24 * T), (rounds, 16)] := List.mem_cons_self ..
  have hwo : ob.toNat + 76800 ≤ 2 ^ 64 := (H4.run.block_reg he hbo).2.2.1
  refine H6.goW hp he [] (vals [c.wb.1]) okgpD trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) ⟨rbx6, trivial⟩ ⟨f6.get 1 rfl, trivial⟩ trivial trivial trivial ⟨hnull hsb hne6, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st7 H7 W7 ↦ ?_, trivial⟩
  have B67 := W7.blocks he H6.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have f7 := (W7.fws [(176, .bin .add .W64 (.lit 40) (.var 0), c.wb.1 + BitVec.ofNat 64 40), (336, .lit 1600, 1600#64), (48, .reg .rax, sb)] (by simp [toGpD]) ⟨(ProverX64V3Clmul.Trace.add_apply _ _).trans (BitVec.add_comm _ _), rfl, hsb, trivial⟩).append
    (W7.fwKeep f6)
  have B07 : BlSame [(wt, 24 * T), (rounds, 16)] st4.data.dmem st7.data.dmem := (B46.sub fun _ h ↦ List.mem_cons_of_mem _ h).trans (B67.sub fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have Z : ∀ g < 24, 0 ≤ g → Arr 2 st7.data.dmem (sb + BitVec.ofNat 64 (514 * g)) 257 (fun _ ↦ 0) ∧ Arr 2 st7.data.dmem (ob + BitVec.ofNat 64 (3200 * g)) 1600 fun _ ↦ 0 := fun g hg _ ↦ by
    constructor
    · refine (arr_zero Z6 (u := 514 * g) (n := 257) (by omega)).agree fun j hj ↦ ?_
      rw [Prove.add_add_ofNat]
      exact B67 _ (List.mem_cons_self ..) _ (inRange_of_lt _ (by show _ < 12336; omega))
    · refine (arr_zero Z4 (u := 3200 * g) (n := 1600) (by omega)).agree fun j hj ↦ ?_
      rw [Prove.add_add_ofNat]
      have hq : InRange ob 76800 (ob + BitVec.ofNat 64 (3200 * g + j)) := inRange_of_lt _ (by omega)
      exact (B67 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ hq).trans (B46 _ (List.mem_cons_self ..) _ hq)
  have G7 : GrpAt k c lines ob sb [(wt, 24 * T), (rounds, 16)] σ6 st7 365 0 σ6 st7 :=
    ⟨H7, Ke.start he H7 _ (by simp), W7.reg (v := .lit 0) (by simp [toGpD]) rfl,
      W7.reg (v := .bin .add .W64 (.reg .rax) (.lit 8)) (by simp [toGpD]) (by rw [ev_bin, ev_reg, env_reg, hsb, ev_lit, ProverX64V3Clmul.Trace.add_apply]), fun _ h ↦ absurd h (Nat.not_lt_zero _), Z⟩
  exact .done _ (.inl ⟨sb, σ6, G7, f7, B07⟩)

/-- **The positions, grouped by each digit of their weights.** -/
theorem groups_run (hp : Placed Row.layerCode k) (L : Lib c S) (he : LEntry c) (N : Nums c P d₀) (Q : At328 k c P d₀ rounds eqb wt lines σc st) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ ob sb σ', At471 k c P d₀ rounds wt ob sb lines σ' st') st := by
  obtain ⟨H, fw, rdi, r13, r14, r15, hro, hwt⟩ := Q
  generalize hT : 2 * heldOf c.w.written (2 ^ (P - 5)) = T at *
  refine bindR ((grp_free hp L he N.high H fw rdi r13 r14 r15).mono fun _ h ↦ .inl h) fun st2 ⟨σ2, H2, f2, B2⟩ _ ↦ bindR (grp_ob hp L he N H2 (f2.sub fun p hp ↦ by
    obtain rfl := List.mem_singleton.mp hp
    simp [W132]) (f2.sub fun p hp ↦ ?_)) fun st4 ⟨ob, σ4, H4, a1, a2, a3, f4, Z4, B4⟩ _ ↦ bindR (grp_sb hp L he H4 a1 a2 a3 f4 Z4) fun st7 ⟨sb, σ6, G7, f7, B7⟩ _ ↦ ?_
  · rcases List.mem_append.mp hp with h | h
    · exact List.mem_append_left _ h
    · refine List.mem_append_right _ ?_
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_of_mem_drop (i := 4) h)
  refine (grp_loop hp L he N (f7.sub fun p hp ↦ ?_) 23 0 (by decide) σ6 st7 G7).mono fun st8 h ↦ h.imp_left fun ⟨σ8, G8⟩ ↦ ⟨ob, sb, σ8, ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact List.mem_append_right _ (List.mem_cons_self ..)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.mem_append_left _ (by simp)
    · exact List.mem_append_left _ (List.mem_singleton.mp hp ▸ List.mem_cons_self ..)
  have H7 := G7.at_
  have hoff : ∀ b ∈ [((wt, 24 * T) : Region), (rounds, 16)], ∀ q, InRange b.1 b.2 q → ¬False ∧ ¬GrpD ob sb q := fun b hb q hq ↦ ⟨id, fun h ↦ by
    have hb7 : b ∈ (ob, 76800) :: [((wt, 24 * T) : Region), (rounds, 16)] := List.mem_cons_of_mem _ hb
    have q7 := List.pairwise_cons.mp H7.run.blApart
    have hR := fun b hb ↦ (H7.run.block_reg he (b := b) hb).2.2.1
    rcases h with h | h
    · exact H7.run.head_off he hb7 hq h
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_cons.mp q7.2).1 _ hb) (hR _ (by simp)) (hR _ (List.mem_cons_of_mem _ hb7)) hq h⟩
  have B08 := ((B2.trans B4).trans B7).trans (G8.ke.blk he H7.run (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hoff)
  subst hT
  refine ⟨G8.at_, G8.ke.fw (f7.sub fun p hp ↦ ?_), hro.same B08 (by simp), hwt.same B08 (List.mem_cons_self ..) (Nat.le_refl _), G8.done⟩
  rcases List.mem_append.mp hp with h | h
  · simp only [Wgr, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | h
    · exact List.mem_append_right _ (List.mem_cons_self ..)
    · exact List.mem_append_left _ (by simp)
    · exact List.mem_append_left _ (by simp)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (by simpa using h))))
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.groups_run
