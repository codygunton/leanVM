module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.ScanNext
public import ProverX64V3Clmul.KeccakGkr.OpenFn.GrowCall
public import ProverAsm.Runtime.X64.GrowOneKg
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.ScanNext
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
import ProverAsm.Heavy

/-!
# The groups of the weighted slots (x86-64)

The code cuts the vector of the weighted slots into groups, the largest power of two up to `8` at a time, and pushes a slice for each: a window's number, which is `0`, the address of the first slot, the number of slots.

- `GrpAt`: the groups' entries; `GrpS`: what the loop keeps, with the groups `gs` done and the slots `l` left;
- `grp_head`: from directive `385`, with a slot left, to the push, where the vector may have grown; `grp_push`: the push;
- `groups_run`: from `368` to `400`, where all groups are there.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Statement.RawVec (RawVecAt)
open ProverAsm.Runtime.X64.GrowOneKg (growOneSym)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor GrowFits)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverAsm.Model.KeccakGkr (slotsUpto splitGroups splitGroups_step splitGroups_nil grpSize grpSize_pos grpSize_le slotsUpto_length_le)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The weighted slots. -/
abbrev OCall.sl (c : OCall) : List Nat := slotsUpto c.inputsT 64

/-- The place of group `t`'s first slot among all. -/
def gst (gs : List (List Nat)) (t : Nat) : Nat := (gs.take t).flatten.length

/-- **The entries of the groups `gs`** at `gp`, for slots at `vP`. -/
def GrpAt (d : DataMem) (vP gp : BitVec 64) (gs : List (List Nat)) : Prop := ∀ t < gs.length, WordAt d (gp + BitVec.ofNat 64 (24 * t)) 8 0 ∧
  WordAt d (gp + BitVec.ofNat 64 (24 * t + 8)) 8 (vP + BitVec.ofNat 64 (8 * gst gs t)).toNat ∧ WordAt d (gp + BitVec.ofNat 64 (24 * t + 16)) 8 (gs.getD t []).length

/-- **What the loop keeps** at directive `j`: the groups `gs` are in the vector `hd`, the slots `l` are left. -/
structure GrpS [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP vP : BitVec 64) (C : Nat) (hd : VecHdr) (gs : List (List Nat)) (l : List Nat) (j : Nat) (σc : RtState) (st : MachineState) : Prop where
  in_ : InAt k c lines (hd.block 24 ++ [(vP, 8 * C)]) inP σc j st
  v : SlV c vP C 64 st.data.dmem
  r13 : reg st.data .r13 = vP + BitVec.ofNat 64 (8 * gs.flatten.length)
  r14 : reg st.data .r14 = c.l + BitVec.ofNat 64 104
  r15 : reg st.data .r15 = BitVec.ofNat 64 9223372036854775808
  ws : FWs c st.data.dmem [(80, vP), (32, BitVec.ofNat 64 C), (104, hd.cap), (112, hd.ptr)]
  split : splitGroups c.sl.length c.sl = gs ++ splitGroups l.length l
  join : gs.flatten ++ l = c.sl
  le : gs.length ≤ gs.flatten.length
  cap : gs.length ≤ hd.cap.toNat
  grp : GrpAt st.data.dmem vP hd.ptr gs

/-- The loop's head, with a slot left. -/
structure At385 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP vP : BitVec 64) (C : Nat) (hd : VecHdr) (gs : List (List Nat)) (l : List Nat) (σc : RtState) (st : MachineState) : Prop where
  g : GrpS k c lines inP vP C hd gs l 385 σc st
  ne : l ≠ []
  r12 : reg st.data .r12 = BitVec.ofNat 64 l.length
  cnt : FWs c st.data.dmem [(120, BitVec.ofNat 64 gs.length)]

/-- At the push of the next group, with room for it. -/
structure At374 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP vP : BitVec 64) (C : Nat) (hd : VecHdr) (gs : List (List Nat)) (l : List Nat) (σc : RtState) (st : MachineState) : Prop where
  g : GrpS k c lines inP vP C hd gs l 374 σc st
  ne : l ≠ []
  r12 : reg st.data .r12 = BitVec.ofNat 64 (l.length - grpSize l.length)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (grpSize l.length)
  rbx : reg st.data .rbx = BitVec.ofNat 64 gs.length
  room : gs.length < hd.cap.toNat

/-- All groups are there (directive `400`). -/
structure At400 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP vP : BitVec 64) (C : Nat) (hd : VecHdr) (gs : List (List Nat)) (σc : RtState) (st : MachineState) : Prop where
  g : GrpS k c lines inP vP C hd gs [] 400 σc st
  ne : gs ≠ []
  rbx : reg st.data .rbx = BitVec.ofNat 64 gs.length
  cnt : FWs c st.data.dmem [(120, BitVec.ofNat 64 gs.length)]

/-- `2^63` shifted by the number of leading zeros: the largest power of two. -/
def pwS : Sym := .bin .shr .W64 (.lit 9223372036854775808) (.un .clz .W64 (.var 0))

/-- The group's size: that power, or `8`. -/
def gzS (b : Bool) : Sym := if b then pwS else .lit 8

/-- The size is made; is the vector full? -/
def toGz (j : Nat) (full b : Bool) : To where
  stop := .at j
  regs := [(.rbp, gzS b), (.r12, .bin .sub .W64 (.var 0) (gzS b)), (.rbx, .var 1), (.r13, .reg .r13), (.r14, .reg .r14), (.r15, .lit 9223372036854775808)]
  conds := [(.not (.cmp .eq .W64 (.var 1) (.var 2)), !full), (.cmp .ult .W64 pwS (.lit 8), b)]

abbrev panicFmt : Label := "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt"

def toGp (b : Bool) : To where
  stop := .call panicFmt 2034
  rsp := 8
  conds := [(.cmp .ult .W64 (.var 0) (gzS b), true), (.cmp .ult .W64 pwS (.lit 8), b)]

def toLp : To where
  stop := .at 385
  regs := (.r15, .lit 9223372036854775808) :: (.r14, .ptr 0 104) :: (.r13, .var 1) :: same [.r12]

def toGrow : To where
  stop := .call growOneSym 399
  rsp := 8
  regs := (.rdi, .reg .r14) :: same [.r12, .r13, .r14, .r15, .rbx, .rbp]

def toBk : To where
  stop := .at 374
  regs := same [.r12, .r13, .r14, .r15, .rbx, .rbp]

/-- The place of the next entry. -/
abbrev geS : Sym := .bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 8)
abbrev geAl : List (Sym × Nat × Int) := [(.bin .add .W64 (.var 2) geS, 1, 0), (.bin .add .W64 geS (.var 2), 1, 0)]

/-- The group is pushed: `b` when none is left. -/
def toPg (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := (.r13, .bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .rbp) (.lit 8))) :: (.rbx, .bin .add .W64 (.reg .rbx) (.lit 1)) :: same [.r12, .r14, .r15]
  words := [(1, 0, .lit 0), (1, 8, .reg .r13), (1, 16, .reg .rbp), (0, 120, .bin .add .W64 (.reg .rbx) (.lit 1))]
  fr := [(120, 128)]
  hp := [(1, [(0, 24)])]
  conds := [(.cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.reg .r12)) (.lit 0), b)]

end

public section

sym_walk kLp := run code jumpTargets [385] 368 (gS0 [] [] [] [⟨0, 80, 8, .var 1⟩])
theorem okLp : ∃ lv, run code jumpTargets [385] 368 (gS0 [] [] [] [⟨0, 80, 8, .var 1⟩]) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toLp].any (·.ok lf)) = true := ⟨_, kLp, by heavy_decide⟩

sym_walk kGz := run code jumpTargets [374, 397] 385 (vS [] [] [(.rsp, .ptr 0 16), (.r15, .lit 9223372036854775808), (.r12, .var 0)] [⟨0, 120, 8, .var 1⟩, ⟨0, 104, 8, .var 2⟩])
theorem okGz : ∃ lv, run code jumpTargets [374, 397] 385 (vS [] [] [(.rsp, .ptr 0 16), (.r15, .lit 9223372036854775808), (.r12, .var 0)] [⟨0, 120, 8, .var 1⟩, ⟨0, 104, 8, .var 2⟩]) = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toGp true, toGp false, toGz 374 false true, toGz 374 false false, toGz 397 true true, toGz 397 true false].any (·.ok lf)) = true := ⟨_, kGz, by heavy_decide⟩

sym_walk kGo := run code jumpTargets [] 397 (vS [] [] [(.rsp, .ptr 0 16)] [])
theorem okGo : ∃ lv, run code jumpTargets [] 397 (vS [] [] [(.rsp, .ptr 0 16)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toGrow].any (·.ok lf)) = true := ⟨_, kGo, by heavy_decide⟩

sym_walk kBk := run code jumpTargets [374] 399 (gS0 [] [] [] [])
theorem okBk : ∃ lv, run code jumpTargets [374] 399 (gS0 [] [] [] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toBk].any (·.ok lf)) = true := ⟨_, kBk, by heavy_decide⟩

sym_walk kPg := run code jumpTargets [385, 400] 374 (gS0 [24] [] [] [⟨0, 112, 8, .var 2⟩] geAl)
theorem okPg : ∃ lv, run code jumpTargets [385, 400] 374 (gS0 [24] [] [] [⟨0, 112, 8, .var 2⟩] geAl) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toPg 385 false, toPg 400 true].any (·.ok lf)) = true := ⟨_, kPg, by heavy_decide⟩

theorem callGrow : (398, some growOneSym) ∈ callsIn code 0 code.length := by decide +kernel
theorem growOk : growOneSym ∉ stopEntries ∧ '@' ∉ growOneSym.toList := by decide +kernel

/-- **The size that the code makes** for `n` slots left. -/
theorem gz_val : ∀ n < 65, 0 < n → ∀ b, CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 9223372036854775808) (UnOp.apply .clz .W64 (BitVec.ofNat 64 n))) (BitVec.ofNat 64 8) = b →
    (if b then BinOp.apply .shr .W64 (BitVec.ofNat 64 9223372036854775808) (UnOp.apply .clz .W64 (BitVec.ofNat 64 n)) else BitVec.ofNat 64 8) = BitVec.ofNat 64 (grpSize n) := by decide +kernel

section
variable [Host] {k : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {inP vP : BitVec 64} {σc : RtState} {st st' : MachineState} {S C i j j' : Nat} {hd : VecHdr} {gs : List (List Nat)} {l : List Nat}

omit [Host] in
theorem off8 (p : BitVec 64) (o : Nat) : p + BitVec.ofNat 64 o + 8#64 = p + BitVec.ofNat 64 (o + 8) := Prove.add_add_ofNat p o 8

omit [Host] in
/-- A word of a block that `realloc` copied. -/
theorem word_copied {d d' : DataMem} {a b : BitVec 64} {N o v : Nat} (h : BytesAt d' b (NativeRustcX64.bytesOf d a N)) (hm : Mapped d a N) (ho : o + 8 ≤ N) (hw : WordAt d (a + BitVec.ofNat 64 o) 8 v) :
    WordAt d' (b + BitVec.ofNat 64 o) 8 v := by
  have e : ∀ p : BitVec 64, p + BitVec.ofNat 64 (8 * 0) = p := fun p ↦ BitVec.add_zero p
  have hA : Arr 8 d (a + BitVec.ofNat 64 o) 1 fun _ ↦ v := fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [e]; exact hw
  have h2 := hA.move (p' := b + BitVec.ofNat 64 o) (d' := d') (fun i hi ↦ by
    rw [Prove.add_add_ofNat, Prove.add_add_ofNat]
    exact copied h (by omega) (hm (o + i) (by omega))) 0 (by decide)
  rwa [e] at h2

omit [Host] in
theorem GrpAt.same {d d' : DataMem} (h : GrpAt d vP hd.ptr gs) (hc : gs.length ≤ hd.cap.toNat) (hb : BlSame (hd.block 24) d d') : GrpAt d' vP hd.ptr gs := fun t ht ↦ by
  have h0 : hd.cap ≠ 0 := fun e ↦ by rw [e] at hc; change gs.length ≤ 0 at hc; omega
  have hm : (hd.ptr, 24 * hd.cap.toNat) ∈ hd.block 24 := by unfold VecHdr.block; rw [ite_eq_right h0]; exact List.mem_singleton_self _
  obtain ⟨h1, h2, h3⟩ := h t ht
  exact ⟨hb.word hm (by omega) h1, hb.word hm (by omega) h2, hb.word hm (by omega) h3⟩

/-- **Across a stretch that writes nothing.** -/
theorem GrpS.keep (he : OEntry c) (h : GrpS k c lines inP vP C hd gs l j σc st) {rs : List Reg64} (K : Ke c rs [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st') (hr : ∀ r ∈ [Reg64.r13, .r14, .r15], r ∈ rs)
    (H : AtL k c lines ((hd.block 24 ++ [(vP, 8 * C)]) ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc j' st') : GrpS k c lines inP vP C hd gs l j' σc st' where
  in_ := h.in_.keep he K H fun _ _ _ _ ↦ ⟨id, id⟩
  v := h.v.same (K.blk he h.in_.at_.run (fun b hb ↦ by rw [List.mem_singleton.mp hb]; simp) fun _ _ _ _ ↦ ⟨id, id⟩)
  r13 := (K.regs .r13 (hr _ (by simp))).trans h.r13
  r14 := (K.regs .r14 (hr _ (by simp))).trans h.r14
  r15 := (K.regs .r15 (hr _ (by simp))).trans h.r15
  ws := K.fw h.ws
  split := h.split
  join := h.join
  le := h.le
  cap := h.cap
  grp := h.grp.same h.cap (K.blk he h.in_.at_.run (fun b hb ↦ by simp [hb]) fun _ _ _ _ ↦ ⟨id, id⟩)

/-- At most `64` slots. -/
theorem GrpS.small (h : GrpS k c lines inP vP C hd gs l j σc st) : gs.flatten.length + l.length ≤ 64 := by
  rw [← List.length_append, h.join]
  exact slotsUpto_length_le _ _

/-- **To the push of the next group.** -/
theorem grp_head (hg : GrowOneAbortFor growOneSym 24 8 c.rt S) (hS : Fits c S) (hp : Placed code k) (he : OEntry c) (H : At385 k c lines inP vP C hd gs l σc st) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ hd σ, At374 k c lines inP vP C hd gs l σ st') st := by
  have hsm := H.g.small
  have hl0 : 0 < l.length := List.length_pos_iff.mpr H.ne
  have hle := H.g.le
  have hsz := grpSize_le (n := l.length) (by omega)
  let vs := vals [BitVec.ofNat 64 l.length, BitVec.ofNat 64 gs.length, hd.cap]
  have hcE : ∀ b, (SBool.not (.cmp .eq .W64 (.var 1) (.var 2))).eval (VEnv st.data c.dc [] [] vs (Host.addrOf (k + 2034)).toBitVec) = b → b = !decide (gs.length = hd.cap.toNat) := fun b h ↦ by
    have h : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 gs.length) hd.cap) = b := h
    rw [← h]
    congr 1
    have e : hd.cap = BitVec.ofNat 64 hd.cap.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [e, cmp_eq_small (by omega) hd.cap.isLt, ← e]
  -- What the code after the sizes has.
  have key : ∀ (j : Nat) (full b : Bool) st1, Went k c lines ((hd.block 24 ++ [(vP, 8 * C)]) ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc (VEnv st.data c.dc [] [] vs (Host.addrOf (k + 2034)).toBitVec) (toGz j full b) st st1 →
      GrpS k c lines inP vP C hd gs l j σc st1 ∧ reg st1.data .r12 = BitVec.ofNat 64 (l.length - grpSize l.length) ∧ reg st1.data .rbp = BitVec.ofNat 64 (grpSize l.length) ∧ reg st1.data .rbx = BitVec.ofNat 64 gs.length ∧
        FWs c st1.data.dmem [(120, BitVec.ofNat 64 gs.length)] ∧ full = decide (gs.length = hd.cap.toNat) := fun j full b st1 W ↦ by
    have H1 := W.at he H.g.in_.at_ (j := j) (fun q h ↦ absurd h (heap0 rfl)) (.inl rfl) rfl
    have hb := W.conds (.cmp .ult .W64 pwS (.lit 8), b) (by simp [toGz])
    have hz : (gzS b).eval (VEnv st.data c.dc [] [] vs (Host.addrOf (k + 2034)).toBitVec) = BitVec.ofNat 64 (grpSize l.length) := by
      have := gz_val l.length (by omega) hl0 b hb
      cases b <;> exact this
    have K1 : Ke c [.r13, .r14, .r15] [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st1 := ⟨fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact W.regs (.r13, .reg .r13) (by simp [toGz])
      · exact W.regs (.r14, .reg .r14) (by simp [toGz])
      · exact (W.regs (.r15, .lit 9223372036854775808) (by simp [toGz])).trans H.g.r15.symm, (W.kf (rs := []) fun r hr ↦ absurd hr List.not_mem_nil).lst⟩
    refine ⟨H.g.keep he K1 (fun _ h ↦ h) H1, ?_, (W.regs (.rbp, gzS b) (by simp [toGz])).trans hz, W.regs (.rbx, .var 1) (by simp [toGz]), W.fwKeep H.cnt, ?_⟩
    · refine (W.regs (.r12, .bin .sub .W64 (.var 0) (gzS b)) (by simp [toGz])).trans ?_
      show BinOp.apply .sub .W64 (BitVec.ofNat 64 l.length) ((gzS b).eval _) = _
      rw [hz, sub_apply hsz]
    · have := hcE _ (W.conds (.not (.cmp .eq .W64 (.var 1) (.var 2)), !full) (by simp [toGz]))
      simpa using this
  have hpan : ∀ b st1, Went k c lines ((hd.block 24 ++ [(vP, 8 * C)]) ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc (VEnv st.data c.dc [] [] vs (Host.addrOf (k + 2034)).toBitVec) (toGp b) st st1 → False := fun b st1 W ↦ by
    have hb := W.conds (.cmp .ult .W64 pwS (.lit 8), b) (by simp [toGp])
    have hz : (gzS b).eval (VEnv st.data c.dc [] [] vs (Host.addrOf (k + 2034)).toBitVec) = BitVec.ofNat 64 (grpSize l.length) := by
      have := gz_val l.length (by omega) hl0 b hb
      cases b <;> exact this
    have h := W.conds (.cmp .ult .W64 (.var 0) (gzS b), true) (by simp [toGp])
    have h : CmpOp.apply .ult .W64 (BitVec.ofNat 64 l.length) ((gzS b).eval _) = true := h
    rw [hz, cmp_ult_small (by omega) (by omega), decide_eq_true_eq] at h
    omega
  have hnf : ∀ b st1, Went k c lines ((hd.block 24 ++ [(vP, 8 * C)]) ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc (VEnv st.data c.dc [] [] vs (Host.addrOf (k + 2034)).toBitVec) (toGz 374 false b) st st1 →
      Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ hd σ, At374 k c lines inP vP C hd gs l σ st') st1 := fun b st1 W ↦ by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := key 374 false b st1 W
    have := H.g.cap
    exact .done _ (.inl ⟨hd, σc, a1, H.ne, a2, a3, a4, by simp at a6; omega⟩)
  -- The vector is full.
  have hfl : ∀ b st1, Went k c lines ((hd.block 24 ++ [(vP, 8 * C)]) ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc (VEnv st.data c.dc [] [] vs (Host.addrOf (k + 2034)).toBitVec) (toGz 397 true b) st st1 →
      Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ hd σ, At374 k c lines inP vP C hd gs l σ st') st1 := fun b st1 W ↦ by
    obtain ⟨G1, b12, bbp, bbx, hcnt, a6⟩ := key 397 true b st1 W
    have hfull : hd.cap.toNat = gs.length := (by simpa using a6.symm : gs.length = hd.cap.toNat).symm
    refine G1.in_.at_.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 399)).toBitVec (known := []) okGo trivial trivial (ap_ro (by simp)) trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st2 W2 _ ↦ ?_, trivial⟩
    have H2 := W2.call he G1.in_.at_ (ours0 rfl) (l := growOneSym) (j := 399) rfl rfl
    have hk2 : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15, .rbx, .rbp], reg st2.data r = reg st1.data r := fun r hr ↦ W2.regs (r, .reg r) (by
      simp only [toGrow, List.mem_cons, same, List.mem_map]; exact .inr ⟨r, by simpa using hr, rfl⟩)
    have hw2 : FWs c st2.data.dmem [(80, vP), (32, BitVec.ofNat 64 C), (104, hd.cap), (112, hd.ptr)] := W2.fwKeep G1.ws
    have hbs : (hd.block 24).Sublist ((hd.block 24 ++ [(vP, 8 * C)]) ++ inB inP :: c.mv.taken) := by rw [List.append_assoc]; exact List.sublist_append_left _ _
    have hks : ((vP, 8 * C) :: inB inP :: c.mv.taken).Sublist ((hd.block 24 ++ [(vP, 8 * C)]) ++ inB inP :: c.mv.taken) := by rw [List.append_assoc]; exact List.sublist_append_right _ _
    refine H2.grow hg hS he (W.reach.trans W2.reach) callGrow growOk (o := 104) ((W2.regs (.rdi, .reg .r14) (by simp [toGrow])).trans G1.r14) (by decide) (by decide) (hd := hd) ⟨hw2.get 2 rfl, by rw [off8]; exact hw2.get 3 rfl⟩ hbs hks (fun b hb hm ↦ ?_)
      (by omega) (by unfold GrowFits; omega) fun st3 σ3 h' H3 K3 hraw hcap _ hby hbl3 hre3 ↦ ?_
    · have hap := H2.run.blApart
      rw [List.append_assoc] at hap
      have h1 := (List.pairwise_append.mp hap).2.2 b hb b hm
      obtain ⟨-, -, h3, -⟩ := H2.run.block_reg he (hbs.subset hb)
      have h4 := (H2.run.block_reg he (hbs.subset hb)).1
      unfold Apart at h1
      unfold NoWrap at h3
      omega
    have hb2 : BlSame ((hd.block 24 ++ [(vP, 8 * C)]) ++ inB inP :: c.mv.taken) st1.data.dmem st2.data.dmem := W2.blocks he G1.in_.at_.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
    have hcap0 : h'.cap ≠ 0 := fun e ↦ by rw [e] at hcap; change 0 = _ at hcap; omega
    have hbk : h'.block 24 = [(h'.ptr, 24 * h'.cap.toNat)] := ite_eq_right hcap0
    have hk3 : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15, .rbx, .rbp], reg st3.data r = reg st1.data r := fun r hr ↦ (K3.regs r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hk2 r hr)
    have hw3 := K3.fw (hw2.sub (ws' := [(80, vP), (32, BitVec.ofNat 64 C)]) (by simp))
    have hinP : inP ∈ [inP] := List.mem_singleton_self _
    have G3 : GrpS k c lines inP vP C h' gs l 399 σ3 st3 := {
      in_ := ⟨by rw [hbk]; exact H3, K3.fw (W2.fwKeep G1.in_.ws), (G1.in_.ins.same (m := 98304) hb2 (by simp) (by decide)).same (m := 98304) hbl3 (by simp) (by decide), G1.in_.al,
        G1.in_.held.trans ((hb2.sub fun b hb ↦ List.mem_append_right _ (List.mem_cons_of_mem _ hb)).trans (hbl3.sub fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))⟩
      v := (G1.v.same (hb2.sub (by simp))).same (hbl3.sub (by simp))
      r13 := (hk3 .r13 (by simp)).trans G1.r13
      r14 := (hk3 .r14 (by simp)).trans G1.r14
      r15 := (hk3 .r15 (by simp)).trans G1.r15
      ws := (hw3.append (FWs.cons (o := 104) (v := h'.cap) hraw.1 (FWs.cons (o := 112) (v := h'.ptr) (by rw [← off8 c.l 104]; exact hraw.2) FWs.nil)))
      split := G1.split
      join := G1.join
      le := G1.le
      cap := by rw [hcap]; omega
      grp := fun t ht ↦ by
        have h0 : hd.cap ≠ 0 := fun e ↦ by rw [e] at hfull; change 0 = _ at hfull; omega
        have hm : (hd.ptr, 24 * hd.cap.toNat) ∈ hd.block 24 := by unfold VecHdr.block; rw [ite_eq_right h0]; exact List.mem_singleton_self _
        have hG := G1.grp.same G1.cap (hb2.sub fun b hb ↦ by simp [hb]) t ht
        have mv : ∀ {o v : Nat}, o + 8 ≤ 24 * hd.cap.toNat → WordAt st2.data.dmem (hd.ptr + BitVec.ofNat 64 o) 8 v → WordAt st3.data.dmem (h'.ptr + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
          word_copied hby (H2.run.block_reg he (hbs.subset hm)).2.1 ho hw
        exact ⟨mv (by omega) hG.1, mv (by omega) hG.2.1, mv (by omega) hG.2.2⟩ }
    refine H3.goW hp he [] (fun _ ↦ 0) okBk trivial rfl trivial (ap_ro (by simp)) trivial trivial trivial trivial trivial trivial ⟨(fun q h ↦ absurd h (heap0 rfl)), trivial⟩ ⟨fun st4 H4 W4 ↦ ?_, trivial⟩
    have K4 : Ke c [.r12, .r13, .r14, .r15, .rbx, .rbp] [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σ3 σ3 st3 st4 := W4.kf fun r hr ↦ List.mem_map_of_mem hr
    exact .done _ (.inl ⟨h', σ3, G3.keep he K4 (by simp) (by rw [hbk]; exact H4), H.ne, (K4.regs .r12 (by simp)).trans ((hk3 .r12 (by simp)).trans b12), (K4.regs .rbp (by simp)).trans ((hk3 .rbp (by simp)).trans bbp),
      (K4.regs .rbx (by simp)).trans ((hk3 .rbx (by simp)).trans bbx), by rw [hcap]; omega⟩)
  exact H.g.in_.at_.go hp he [] [] vs (Host.addrOf (k + 2034)).toBitVec (known := [(.r15, .lit 9223372036854775808), (.r12, .var 0)]) okGz trivial trivial (ap_ro (by simp)) ⟨H.g.r15, H.r12, trivial⟩
    ⟨by exact H.cnt.get 0 rfl, by exact H.g.ws.get 2 rfl, trivial⟩ trivial trivial trivial ⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial⟩
    ⟨ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, ours0 rfl, trivial⟩
    ⟨fun st1 W _ ↦ (hpan _ st1 W).elim, fun st1 W _ ↦ (hpan _ st1 W).elim, fun st1 W _ ↦ hnf _ st1 W, fun st1 W _ ↦ hnf _ st1 W, fun st1 W _ ↦ hfl _ st1 W, fun st1 W _ ↦ hfl _ st1 W, trivial⟩

omit [Host] in
/-- The entries with one more, written after the last. -/
theorem grpAt_push {d d' : DataMem} {gp : BitVec 64} {x : List Nat} {g : Nat} (h : GrpAt d vP gp gs) (hx : x.length = g) (ha : ∀ j < 24 * gs.length, d'.get? (gp + BitVec.ofNat 64 j) = d.get? (gp + BitVec.ofNat 64 j))
    (h0 : WordAt d' (gp + BitVec.ofNat 64 (24 * gs.length + 0)) 8 0) (h1 : WordAt d' (gp + BitVec.ofNat 64 (24 * gs.length + 8)) 8 (vP + BitVec.ofNat 64 (8 * gs.flatten.length)).toNat)
    (h2 : WordAt d' (gp + BitVec.ofNat 64 (24 * gs.length + 16)) 8 g) : GrpAt d' vP gp (gs ++ [x]) := by
  intro t ht
  have hlen : (gs ++ [x]).length = gs.length + 1 := by simp
  rw [hlen] at ht
  have e1 : gst (gs ++ [x]) t = gst gs t := by unfold gst; rw [List.take_append_of_le_length (by omega)]
  rcases Nat.lt_or_ge t gs.length with h3 | h3
  · obtain ⟨a1, a2, a3⟩ := h t h3
    have mv : ∀ {o v : Nat}, o + 8 ≤ 24 * gs.length → WordAt d (gp + BitVec.ofNat 64 o) 8 v → WordAt d' (gp + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦ hw.of_agree fun i hi ↦ by
      rw [Prove.add_add_ofNat]
      exact ha _ (by omega)
    have e2 : (gs ++ [x]).getD t [] = gs.getD t [] := by simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h3]
    rw [e1, e2]
    exact ⟨mv (by omega) a1, mv (by omega) a2, mv (by omega) a3⟩
  · obtain rfl : t = gs.length := by omega
    have e2 : (gs ++ [x]).getD gs.length [] = x := by simp
    have e3 : gst gs gs.length = gs.flatten.length := by unfold gst; rw [List.take_length]
    rw [e1, e2, e3, hx]
    exact ⟨h0, h1, h2⟩

/-- **The next group is pushed.** -/
theorem grp_push (hp : Placed code k) (he : OEntry c) (H : At374 k c lines inP vP C hd gs l σc st) : Eventually (step1 Host.exe)
    (fun st' ↦ At385 k c lines inP vP C hd (gs ++ [l.take (grpSize l.length)]) (l.drop (grpSize l.length)) σc st' ∨ (l.drop (grpSize l.length) = [] ∧ At400 k c lines inP vP C hd (gs ++ [l.take (grpSize l.length)]) σc st')) st := by
  have hsm := H.g.small
  have hl0 : 0 < l.length := List.length_pos_iff.mpr H.ne
  have hsz := grpSize_le (n := l.length) (by omega)
  have hps := grpSize_pos (n := l.length)
  have hle := H.g.le
  have hrm := H.room
  have h12 := H.r12
  have hbp := H.rbp
  have hst := splitGroups_step H.ne
  generalize grpSize l.length = g at h12 hbp hst hsz hps ⊢
  have h0 : hd.cap ≠ 0 := fun e ↦ by rw [e] at hrm; change _ < 0 at hrm; omega
  have hbk : hd.block 24 = [(hd.ptr, 24 * hd.cap.toNat)] := ite_eq_right h0
  have hpB : (hd.ptr, 24 * hd.cap.toNat) ∈ (hd.block 24 ++ [(vP, 8 * C)]) ++ inB inP :: c.mv.taken := by rw [hbk]; simp
  have hR := H.g.in_.at_.run
  have hrS : Reg1 c.dc st.data (hd.ptr + BitVec.ofNat 64 (24 * gs.length), 24) := (hR.block_reg he hpB).sub (by decide) (by show 24 * gs.length + 24 ≤ 24 * hd.cap.toNat; omega)
  have hcn := (hR.block_reg he hpB).2.2.1
  have hmul : BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg st.data .rbx) (BinOp.apply .mul .W64 (reg st.data .rbx) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (24 * gs.length) := by
    rw [H.rbx, ProverX64V3Clmul.Trace.mul_apply, add_small, ProverX64V3Clmul.Trace.mul_apply]; congr 1; omega
  have hOurs : ∀ (T : To), T.hp = [(1, [(0, 24)])] → ∀ q, T.Heap (VEnv st.data c.dc [(hd.ptr + BitVec.ofNat 64 (24 * gs.length), 24)] [] (vals [0, 0, hd.ptr])) q → InRange hd.ptr (24 * hd.cap.toNat) q :=
    fun T hT q hq ↦ inRange_sub (heap1 hT (b := hd.ptr + BitVec.ofNat 64 (24 * gs.length)) (n := 24) rfl hq) (by omega)
  have fin : ∀ (j : Nat) (b : Bool) st4, AtL k c lines ((hd.block 24 ++ [(vP, 8 * C)]) ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc j st4 → Went k c lines ((hd.block 24 ++ [(vP, 8 * C)]) ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc
      (VEnv st.data c.dc [(hd.ptr + BitVec.ofNat 64 (24 * gs.length), 24)] [] (vals [0, 0, hd.ptr])) (toPg j b) st st4 →
      GrpS k c lines inP vP C hd (gs ++ [l.take g]) (l.drop g) j σc st4 ∧ reg st4.data .r12 = BitVec.ofNat 64 (l.drop g).length ∧ reg st4.data .rbx = BitVec.ofNat 64 (gs ++ [l.take g]).length ∧
        FWs c st4.data.dmem [(120, BitVec.ofNat 64 (gs ++ [l.take g]).length)] ∧ b = decide ((l.drop g).length = 0) := fun j b st4 H4 W ↦ by
    have K4 := W.ke (rs := [.r12, .r14, .r15]) rfl fun r hr ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hr))
    have hb4 : BlSame ((vP, 8 * C) :: inB inP :: c.mv.taken) st.data.dmem st4.data.dmem := W.blocks he hR (fun b hb ↦ by rw [List.append_assoc]; exact List.mem_append_right _ hb) fun b hb q hq hq' ↦ by
      have hR' := hR
      rw [hbk] at hR'
      exact hR'.head_off he hb hq (hOurs _ rfl q hq')
    have hwE : ∀ o v, (1, o, v) ∈ (toPg j b).words → WordAt st4.data.dmem (hd.ptr + BitVec.ofNat 64 (24 * gs.length + o)) 8 (v.eval (VEnv st.data c.dc [(hd.ptr + BitVec.ofNat 64 (24 * gs.length), 24)] [] (vals [0, 0, hd.ptr]))).toNat := fun o v h ↦ by
      rw [← Prove.add_add_ofNat hd.ptr (24 * gs.length) o]; exact W.words (1, o, v) h
    have htl : (l.take g).length = g := by rw [List.length_take]; omega
    have hgN : (BitVec.ofNat 64 g).toNat = g := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hdl : (l.drop g).length = l.length - g := List.length_drop ..
    have hfl : (gs ++ [l.take g]).flatten.length = gs.flatten.length + g := by simp [htl]
    have hlen : (gs ++ [l.take g]).length = gs.length + 1 := by simp
    refine ⟨{
      in_ := H.g.in_.keep he K4 H4 fun b hb q hq ↦ ⟨id, fun hq' ↦ ?_⟩
      v := H.g.v.same (hb4.sub (by simp))
      r13 := ?_
      r14 := (K4.regs .r14 (by simp)).trans H.g.r14
      r15 := (K4.regs .r15 (by simp)).trans H.g.r15
      ws := W.fwKeep H.g.ws
      split := ?_
      join := by rw [List.flatten_append, List.append_assoc]; simpa using H.g.join
      le := by rw [hfl, hlen]; omega
      cap := by rw [hlen]; omega
      grp := ?_ }, ?_, ?_, ?_, ?_⟩
    · have hR' := hR
      rw [hbk] at hR'
      exact hR'.head_off he (b' := b) (List.mem_cons_of_mem _ hb) hq (hOurs _ rfl q hq')
    · refine (W.regs (.r13, .bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .rbp) (.lit 8))) (by simp [toPg])).trans ?_
      show BinOp.apply .add .W64 (reg st.data .r13) (BinOp.apply .mul .W64 (reg st.data .rbp) (BitVec.ofNat 64 8)) = _
      rw [H.g.r13, hbp, ProverX64V3Clmul.Trace.mul_apply, addp_apply, hfl]
      congr 2; omega
    · rw [H.g.split, hst]
      simp
    · exact grpAt_push H.g.grp htl (fun j hj ↦ W.off he hR hpB (Sub.refl _) rfl (r := 1) (o := 24 * gs.length) (m := 24) rfl (by show 24 * gs.length + 24 ≤ 24 * hd.cap.toNat; omega) (by show j < 24 * hd.cap.toNat; omega) (.inl hj))
        (hwE 0 (.lit 0) (by simp [toPg])) (by rw [← H.g.r13]; exact hwE 8 (.reg .r13) (by simp [toPg])) (by rw [← hgN, ← hbp]; exact hwE 16 (.reg .rbp) (by simp [toPg]))
    · rw [hdl]; exact (K4.regs .r12 (by simp)).trans h12
    · rw [hlen]
      refine (W.regs (.rbx, .bin .add .W64 (.reg .rbx) (.lit 1)) (by simp [toPg])).trans ?_
      show BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 1) = _
      rw [H.rbx, add_small]
    · rw [hlen]
      refine W.fws [(120, .bin .add .W64 (.reg .rbx) (.lit 1), BitVec.ofNat 64 (gs.length + 1))] (by simp [toPg]) ⟨?_, trivial⟩
      show BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 1) = _
      rw [H.rbx, add_small]
    · have h := W.conds _ (List.mem_singleton_self _)
      have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r12) (reg st.data .r12)) (BitVec.ofNat 64 0) = b := h
      rw [and_self_ap, h12, cmp_eq_small (by omega) (by decide)] at h
      rw [hdl]; exact h.symm
  refine H.g.in_.at_.goW hp he [(hd.ptr + BitVec.ofNat 64 (24 * gs.length), 24)] (vals [0, 0, hd.ptr]) okPg ⟨rfl, trivial⟩ rfl ⟨hrS, trivial⟩ (ap_one _ _) trivial ⟨by exact H.g.ws.get 3 rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    ⟨(fun q hq ↦ .inr ⟨_, hpB, hOurs _ rfl q hq⟩), (fun q hq ↦ .inr ⟨_, hpB, hOurs _ rfl q hq⟩), trivial⟩ ⟨fun st4 H4 W ↦ ?_, fun st4 H4 W ↦ ?_, trivial⟩
  · show BinOp.apply .add .W64 hd.ptr (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg st.data .rbx) (BinOp.apply .mul .W64 (reg st.data .rbx) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = hd.ptr + BitVec.ofNat 64 (24 * gs.length) + BitVec.ofInt 64 0
    rw [hmul, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
  · show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg st.data .rbx) (BinOp.apply .mul .W64 (reg st.data .rbx) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) hd.ptr = hd.ptr + BitVec.ofNat 64 (24 * gs.length) + BitVec.ofInt 64 0
    rw [hmul, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  · obtain ⟨a1, a2, a3, a4, a5⟩ := fin _ _ st4 H4 W
    exact .done _ (.inl ⟨a1, fun e ↦ by rw [e] at a5; simp at a5, a2, a4⟩)
  · obtain ⟨a1, a2, a3, a4, a5⟩ := fin _ _ st4 H4 W
    have e : l.drop g = [] := List.eq_nil_of_length_eq_zero (by simpa using a5.symm)
    rw [e] at a1
    exact .done _ (.inr ⟨e, a1, by simp, a3, a4⟩)

/-- **All groups are made.** -/
theorem grp_loop (hg : GrowOneAbortFor growOneSym 24 8 c.rt S) (hS : Fits c S) (hp : Placed code k) (he : OEntry c) (n : Nat) : ∀ {hd : VecHdr} {gs : List (List Nat)} {l : List Nat} {σc : RtState} {st : MachineState}, l.length ≤ n →
    At385 k c lines inP vP C hd gs l σc st → Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ hd gs σ, At400 k c lines inP vP C hd gs σ st') st := by
  induction n with
  | zero => intro hd gs l σc st hn H; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) H.ne
  | succ n ih =>
    intro hd gs l σc st hn H
    refine bindR (grp_head hg hS hp he H) fun st1 ⟨hd1, σ1, H1⟩ _ ↦ bindR ((grp_push hp he H1).mono fun _ h ↦ .inl h) fun st2 h2 _ ↦ ?_
    rcases h2 with h2 | ⟨-, h2⟩
    · have := grpSize_pos (n := l.length)
      have hl0 : 0 < l.length := List.length_pos_iff.mpr H.ne
      exact ih (by rw [List.length_drop]; omega) h2
    · exact .done _ (.inl ⟨_, _, _, h2⟩)

/-- **The groups**, from the end of the scan. -/
theorem groups_run (hg : GrowOneAbortFor growOneSym 24 8 c.rt S) (hS : Fits c S) (hp : Placed code k) (he : OEntry c) (H : At368 k c lines inP vP C σc st) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ hd gs σ, At400 k c lines inP vP C hd gs σ st') st := by
  refine bindR (A := fun st' ↦ At385 k c lines inP vP C ⟨0, 8⟩ [] c.sl σc st') (H.in_.at_.goW hp he [] (vals [0, vP]) okLp trivial rfl trivial (ap_ro (by simp)) trivial ⟨by exact H.ws.get 0 rfl, trivial⟩ trivial trivial trivial trivial
    ⟨(fun q h ↦ absurd h (heap0 rfl)), trivial⟩ ⟨fun st1 H1 W ↦ .done _ (.inl ?_), trivial⟩) fun st1 H1 _ ↦ grp_loop hg hS hp he _ (Nat.le_refl _) H1
  have K1 : Ke c [.r12] [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st1 := W.kf fun r hr ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hr)))
  have hw := W.fwKeep H.ws
  refine ⟨⟨H.in_.keep he K1 (bl' := (⟨0, 8⟩ : VecHdr).block 24 ++ [(vP, 8 * C)]) H1 fun _ _ _ _ ↦ ⟨id, id⟩, H.v.same (K1.blk he H.in_.at_.run (fun b hb ↦ by rw [List.mem_singleton.mp hb]; simp) fun _ _ _ _ ↦ ⟨id, id⟩),
    (W.regs (.r13, .var 1) (by simp [toLp])).trans (BitVec.add_zero _).symm, W.regs (.r14, .ptr 0 104) (by simp [toLp]), W.regs (.r15, .lit 9223372036854775808) (by simp [toLp]),
    hw.sub (by simp), (List.nil_append _).symm, List.nil_append _, Nat.le_refl _, Nat.zero_le _, fun t ht ↦ absurd ht (Nat.not_lt_zero _)⟩, H.v.ne, (K1.regs .r12 (by simp)).trans H.r12, hw.sub (by simp)⟩

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.groups_run
