module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Groups
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Tools
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Tools
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Groups
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
import ProverAsm.Heavy

/-!
# `open`: to the folds' dispatch (x86-64)

`step_sums` makes a `BitFold` of each group of slots, in a new buffer of `56` bytes for each. Here are the code from the groups (directive `400`) and from a scan without a weighted slot (`100`) to the job's words
(`110`) and the call of `__tls_get_addr` for `IN_TASK`'s address (`122`), up to the dispatch's head (`123`).

- `FoldS`: what the code keeps from `110` to the end of the folds: the three vectors, of the slots, of the groups and of the outputs, and the words that the job reads;
- `fold_none`, `fold_alloc`: to `110`; `fold_words`: to `123`; `folds_head`: from either start to `123`;
- `AtCall.tls`: a call of `__tls_get_addr`.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Runtime.X64.GrowOneKg (growOneSym)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverAsm.Model.KeccakGkr (slotsUpto splitGroups splitGroups_nil slotsUpto_length_le)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The blocks of the slots' vector `hs`, the groups' `hd`, the outputs' `ho`. -/
def foldBlk (hs hd ho : VecHdr) : List Region := ho.block 56 ++ (hd.block 24 ++ hs.block 8)

/-- The vectors' words, and the closure's environment: the groups' vector and the weights' slice. -/
def foldWs (c : OCall) (hs hd : VecHdr) (n : Nat) : List (Nat × BitVec 64) :=
  [(32, hs.cap), (80, hs.ptr), (104, hd.cap), (112, hd.ptr), (120, BitVec.ofNat 64 n), (344, c.l + BitVec.ofNat 64 104), (352, c.l + BitVec.ofNat 64 456)]

/-- **From the folds' buffer to their end**, at directive `j`: the groups `gs` of the weighted slots, in the three vectors; the run holds the blocks `xb` besides. -/
structure FoldS [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP : BitVec 64) (hs hd ho : VecHdr) (xb : List Region) (gs : List (List Nat)) (j : Nat) (σc : RtState) (st : MachineState) : Prop where
  in_ : InAt k c lines (xb ++ foldBlk hs hd ho) inP σc j st
  ws : FWs c st.data.dmem (foldWs c hs hd gs.length)
  rbx : reg st.data .rbx = BitVec.ofNat 64 gs.length
  r13 : reg st.data .r13 = c.ea
  rbp : reg st.data .rbp = c.ia
  cap : ho.cap = BitVec.ofNat 64 gs.length
  split : splitGroups c.sl.length c.sl = gs
  join : gs.flatten = c.sl
  le : gs.length ≤ c.sl.length
  capS : c.sl.length ≤ hs.cap.toNat ∧ hs.cap.toNat ≤ 64
  capG : gs.length ≤ hd.cap.toNat
  grp : GrpAt st.data.dmem hs.ptr hd.ptr gs
  vals : Arr 8 st.data.dmem hs.ptr c.sl.length fun j ↦ c.sl.getD j 0

/-- The job's words (directive `111` to `120`): the outputs' vector, the closure and its environment. -/
def foldJw (c : OCall) (ho : VecHdr) : List (Nat × BitVec 64) :=
  [(272, ho.cap), (280, ho.ptr), (288, 0), (696, ho.ptr), (160, c.l + BitVec.ofNat 64 696), (168, c.l + BitVec.ofNat 64 344), (416, c.l + BitVec.ofNat 64 160)]

/-- **The folds' dispatch's head** (directive `123`). -/
structure At123 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP : BitVec 64) (hs hd ho : VecHdr) (gs : List (List Nat)) (σc : RtState) (st : MachineState) : Prop where
  s : FoldS k c lines inP hs hd ho [] gs 123 σc st
  jw : FWs c st.data.dmem (foldJw c ho)
  rax : reg st.data .rax = c.X.tb + BitVec.ofNat 64 c.X.dtp

/-- `56` times the number of groups. -/
def b56 : Sym := .bin .mul .W64 (.reg .rbx) (.lit 56)

/-- To `__rust_alloc` of the outputs. -/
def toFa : To where
  stop := .call rustAllocLabel 3804
  rsp := 8
  regs := [(.rdi, b56), (.rsi, .lit 8), (.rbx, .reg .rbx)]
  words := [(0, 344, .ptr 0 104), (0, 352, .ptr 0 456)]
  fr := [(344, 360)]
/-- There is a group, and not too many. -/
def faD : List (SBool × Bool) := [(.or (.cmp .ult .W64 (.reg .rbx) (.lit 164703072086692425)) (.cmp .eq .W64 (.reg .rbx) (.lit 164703072086692425)), false), (.cmp .eq .W64 (.bin .and .W64 b56 b56) (.lit 0), true)]

/-- After it. -/
def toFb : To where
  stop := .at 110
  regs := [(.rax, .reg .rax), (.rbx, .reg .rbx), (.rcx, .reg .rbx), (.r13, .var 0), (.rbp, .var 1)]
def fbD : List (SBool × Bool) := [(.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0), true)]
def fbS (kn : List (Reg64 × Sym)) : SState := vS [8, 8, 8] [1, 2, 3] ((.rsp, .ptr 0 16) :: kn) [⟨2, 0, 8, .var 0⟩, ⟨3, 0, 8, .var 1⟩] [] (argAl 1)

/-- Without a slot: the three vectors are empty. -/
def toFn : To where
  stop := .at 110
  regs := [(.rax, .lit 8), (.rbx, .lit 0), (.rcx, .lit 0), (.r13, .reg .r13), (.rbp, .reg .rbp)]
  words := [(0, 344, .ptr 0 104), (0, 352, .ptr 0 456), (0, 80, .lit 8), (0, 32, .lit 0)]
  fr := [(344, 360), (80, 88), (32, 40)]

/-- To `__tls_get_addr`. -/
def toFw : To where
  stop := .call "__tls_get_addr@PLT" 123
  rsp := 8
  regs := [(.rdi, .label inTaskTlsIndexLabel), (.rbx, .reg .rbx), (.r13, .reg .r13), (.rbp, .reg .rbp)]
  words := [(0, 272, .reg .rcx), (0, 280, .reg .rax), (0, 288, .lit 0), (0, 696, .reg .rax), (0, 160, .ptr 0 696), (0, 168, .ptr 0 344), (0, 416, .ptr 0 160)]
  fr := [(272, 296), (696, 704), (160, 176), (416, 424)]

end

public section

theorem okFa : walkOk [411, 408, 3812] 400 (vS [] [] ((.rsp, .ptr 0 16) :: [(.r14, .ptr 0 104)]) []) faD [toFa] = true := by decide +kernel
theorem okFb : walkOk [110, 409] 3804 (withB [] (withV [] (fbS []))) fbD [toFb] = true := by decide +kernel
theorem okFn : walkOk [110] 100 (vS [] [] ((.rsp, .ptr 0 16) :: []) []) [] [toFn] = true := by decide +kernel
theorem okFw : walkOk [] 110 (vS [] [] ((.rsp, .ptr 0 16) :: []) []) [] [toFw] = true := by decide +kernel
theorem okFe : walkOk [] 3804 (fbS [(.rax, .lit 0)]) [] [toErr 411 8] = true := by decide +kernel
theorem call3803 : (3803, some rustAllocLabel) ∈ callsIn openCode 0 openCode.length := by decide +kernel

section
variable [Host] {k S Si : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState} {inP vP : BitVec 64} {C : Nat} {hs hd ho : VecHdr}
  {gs : List (List Nat)}

/-- **A call of `__tls_get_addr`** on `IN_TASK`'s index. -/
theorem AtCall.tls {R : MachineState → Prop} {j : Nat} (htls : TlsGetAddrSpec c.rt Si c.X.tb) (hplt : PltJmp "__tls_get_addr") (hSi : Fits c Si) (he : OEntry c) (H : AtCall k c lines bl sp' pf' pv σc "__tls_get_addr@PLT" j st)
    (hdi : reg st.data .rdi = addrOf inTaskTlsIndexLabel)
    (cont : ∀ st' σ', AtL k c lines bl sp' pf' pv σ' j st' → Kp c σc [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σ' st st' → BlSame bl st.data.dmem st'.data.dmem → reg st'.data .rax = c.X.tb + BitVec.ofNat 64 c.X.dtp →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hpre, hcr, -⟩ := H.run.callPre he H.rsp H.df hSi
  obtain ⟨i1, i2, i3⟩ := H.run.disp.tlsIdx
  refine Eventually.bind (Spec.apply (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σc) H.pc ⟨hpre, by rw [hdi]; exact i2, by rw [hdi]; exact i3, hcr⟩) fun st' ⟨h1, h2, ⟨⟨σ', hpost, hl, hax, hhk⟩, h4⟩⟩ ↦ ?_
  obtain ⟨a1, a2, -⟩ := H.run.alloc he H.rsp H.df hSi (Skip.Frame.of_post hpost hhk) h2 h4 (List.mem_singleton_self _) fun q hq ↦ .inl hq
  have h3' : LSt c.dc 16 (KeepBut c σc st.data.dmem (fun _ ↦ False) fun _ ↦ False) [(0, 16)] st.data σ' st'.data := a1.sub fun q hq ↦ hq.1
  have K : Kp c σc [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σ' st st' := ⟨fun r hr ↦ hpost.1.1 r hr, h3'⟩
  exact cont st' σ' (H.back he h1 h3' (fun q hq ↦ hq.elim False.elim False.elim) (a2 hl)) K (K.bl he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) (by rw [hax, hdi, i1.2])

omit [Host] in
theorem block_of {h : VecHdr} {n : Nat} (h0 : h.cap ≠ 0) : h.block n = [(h.ptr, n * h.cap.toNat)] := ite_eq_right h0

omit [Host] in
/-- Bytes of a vector's block that stays. -/
theorem vec_agree {h : VecHdr} {n m : Nat} {d d' : DataMem} (hb : BlSame (h.block n) d d') (hm : m ≤ n * h.cap.toNat) : ∀ i < m, d'.get? (h.ptr + BitVec.ofNat 64 i) = d.get? (h.ptr + BitVec.ofNat 64 i) := fun i hi ↦ by
  have h0 : h.cap ≠ 0 := fun e ↦ by rw [e] at hm; change _ ≤ n * 0 at hm; omega
  rw [block_of h0] at hb
  exact hb _ (List.mem_singleton_self _) _ (inRange_of_lt _ (by show i < n * h.cap.toNat; omega))

omit [Host] in
theorem GrpAt.agree {d d' : DataMem} {gp : BitVec 64} (h : GrpAt d vP gp gs) (ha : ∀ j < 24 * gs.length, d'.get? (gp + BitVec.ofNat 64 j) = d.get? (gp + BitVec.ofNat 64 j)) : GrpAt d' vP gp gs := fun t ht ↦ by
  obtain ⟨a1, a2, a3⟩ := h t ht
  have mv : ∀ {o v : Nat}, o + 8 ≤ 24 * gs.length → WordAt d (gp + BitVec.ofNat 64 o) 8 v → WordAt d' (gp + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [Prove.add_add_ofNat]
    exact ha _ (by omega)
  exact ⟨mv (by omega) a1, mv (by omega) a2, mv (by omega) a3⟩

/-- **The folds' state after a stretch** that leaves the slots, the groups and the weights alone. -/
theorem FoldS.keep (he : OEntry c) {lines' : Nat → BitVec 64 × Nat} {σ' : RtState} {st' : MachineState} {j j' : Nat} {xb xb' : List Region} (h : FoldS k c lines inP hs hd ho xb gs j σc st) {rs : List Reg64} {dr : List (Nat × Nat)} {G D : BitVec 64 → Prop}
    (K : Ke c rs dr G D σc σ' st st') (hr : ∀ r ∈ [Reg64.rbx, .r13, .rbp], r ∈ rs) (H : AtL k c lines' ((xb' ++ foldBlk hs hd ho) ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σ' j' st')
    (hD : ∀ b ∈ (hd.block 24 ++ hs.block 8) ++ inB inP :: c.mv.taken, ∀ q, InRange b.1 b.2 q → ¬G q ∧ ¬D q)
    (ho1 : (((inWs c inP).map (·.1)).all fun o ↦ decide (o + 8 ≤ 840) && dr.all fun ab ↦ decide (o + 8 ≤ ab.1) || decide (ab.2 ≤ o)) = true := by rfl)
    (ho2 : (((foldWs c hs hd gs.length).map (·.1)).all fun o ↦ decide (o + 8 ≤ 840) && dr.all fun ab ↦ decide (o + 8 ≤ ab.1) || decide (ab.2 ≤ o)) = true := by rfl) : FoldS k c lines' inP hs hd ho xb' gs j' σ' st' := by
  have hb := K.blk he h.in_.at_.run (bl' := hd.block 24 ++ hs.block 8) (fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hb))) fun b hb ↦ hD b (List.mem_append_left _ hb)
  exact { h with
    in_ := h.in_.keep he K H (fun b hb ↦ hD b (List.mem_append_right _ hb)) ho1
    ws := K.fw h.ws ho2
    rbx := (K.regs .rbx (hr _ (by simp))).trans h.rbx
    r13 := (K.regs .r13 (hr _ (by simp))).trans h.r13
    rbp := (K.regs .rbp (hr _ (by simp))).trans h.rbp
    grp := h.grp.agree (vec_agree (hb.sub fun _ h ↦ List.mem_append_left _ h) (Nat.mul_le_mul_left _ h.capG))
    vals := h.vals.agree (vec_agree (hb.sub fun _ h ↦ List.mem_append_right _ h) (Nat.mul_le_mul_left _ h.capS.1)) }

/-- **No weighted slot**: the three vectors are empty. -/
theorem fold_none (hp : Placed code k) (he : OEntry c) (H : At100 k c lines inP σc st) :
    Eventually (step1 Host.exe) (fun st' ↦ FoldS k c lines inP ⟨0, 8⟩ ⟨0, 8⟩ ⟨0, 8⟩ [] [] 110 σc st' ∧ reg st'.data .rax = 8 ∧ reg st'.data .rcx = 0) st := by
  have hsl : c.sl = [] := H.none
  refine H.in_.at_.goW hp he [] (fun _ ↦ 0) (known := []) (walkOk.ex okFn) trivial rfl trivial (ap_ro (by simp)) trivial trivial trivial trivial trivial trivial ⟨(fun q h ↦ absurd h (heap0 rfl)), trivial⟩ ⟨fun st1 H1 W ↦ .done _ ?_, trivial⟩
  have K1 := W.ke (rs := [.r13, .rbp]) rfl (by simp [toFn])
  have hw := W.fws [(344, .ptr 0 104, c.l + BitVec.ofNat 64 104), (352, .ptr 0 456, c.l + BitVec.ofNat 64 456), (80, .lit 8, 8), (32, .lit 0, 0)] (by simp [toFn]) ⟨rfl, rfl, rfl, rfl, trivial⟩
  refine ⟨⟨H.in_.keep he K1 (bl' := foldBlk ⟨0, 8⟩ ⟨0, 8⟩ ⟨0, 8⟩) H1 fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩, (hw.append (W.fwKeep H.vec)).sub (by simp [foldWs]), W.regs (.rbx, .lit 0) (by simp [toFn]), (K1.regs .r13 (by simp)).trans H.r13,
    (K1.regs .rbp (by simp)).trans H.rbp, rfl, by rw [hsl]; exact splitGroups_nil _, by rw [hsl]; rfl, Nat.zero_le _, by rw [hsl]; decide, Nat.zero_le _, fun t ht ↦ absurd ht (Nat.not_lt_zero _),
    by rw [hsl]; exact fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩, W.regs (.rax, .lit 8) (by simp [toFn]), W.regs (.rcx, .lit 0) (by simp [toFn])⟩

theorem b56_eval {env : Env} {n : Nat} (h : env.regs .rbx = BitVec.ofNat 64 n) : b56.eval env = BitVec.ofNat 64 (56 * n) := by
  show BinOp.apply .mul .W64 (env.regs .rbx) (BitVec.ofNat 64 56) = _
  rw [h, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]

/-- **The outputs' buffer**, or the allocation is refused. -/
theorem fold_alloc (hra : RustAllocSpec c.rt Si) (hSi : Fits c Si) (hp : Placed code k) (he : OEntry c) (H : At400 k c lines inP vP C hd gs σc st) : Eventually (step1 Host.exe)
    (OutL k st fun st' ↦ ∃ ho σ, FoldS k c lines inP ⟨BitVec.ofNat 64 C, vP⟩ hd ho [] gs 110 σ st' ∧ reg st'.data .rax = ho.ptr ∧ reg st'.data .rcx = BitVec.ofNat 64 gs.length) st := by
  have hsm := H.g.small
  have hle := H.g.le
  have hcap : gs.length ≤ hd.cap.toNat := H.g.cap
  have hj : gs.flatten = c.sl := by have := H.g.join; rwa [List.append_nil] at this
  have hsp : splitGroups c.sl.length c.sl = gs := by have := H.g.split; rwa [show splitGroups ([] : List Nat).length [] = [] from splitGroups_nil _, List.append_nil] at this
  have hg0 : 0 < gs.length := List.length_pos_iff.mpr H.ne
  simp only [List.length_nil, Nat.add_zero] at hsm
  have hC := cap_lt H.g.v.cap
  have hCt : (BitVec.ofNat 64 C).toNat = C := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsB : (⟨BitVec.ofNat 64 C, vP⟩ : VecHdr).block 8 = [(vP, 8 * C)] := by
    rw [block_of fun e ↦ by have := congrArg BitVec.toNat e; rw [hCt] at this; change C = 0 at this; omega]
    show [(vP, 8 * (BitVec.ofNat 64 C).toNat)] = _
    rw [hCt]
  have hb56 : b56.eval (VEnv st.data c.dc [] [] (fun _ ↦ 0) (Host.addrOf (k + 3804)).toBitVec) = BitVec.ofNat 64 (56 * gs.length) := b56_eval H.rbx
  refine H.g.in_.at_.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 3804)).toBitVec (known := [(.r14, .ptr 0 104)]) (walkOk.ex okFa) trivial trivial (ap_ro (by simp)) ⟨H.g.r14, trivial⟩ trivial trivial trivial ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩
    ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  · show (CmpOp.apply .ult .W64 (reg st.data .rbx) (BitVec.ofNat 64 164703072086692425) || CmpOp.apply .eq .W64 (reg st.data .rbx) (BitVec.ofNat 64 164703072086692425)) ≠ false
    rw [H.rbx, ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide)]
    simp only [ne_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_and]
    intro h; omega
  · dsimp only
    rw [ev_cmp, ev_bin, hb56, and_self_ap, ev_lit, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
    intro h
    have := of_decide_eq_true h
    omega
  have H1 := W1.call he H.g.in_.at_ (ours0 rfl) (l := rustAllocLabel) (j := 3804) rfl rfl
  have hws : ∀ {bl' σ'} {d : MachineData}, ORun c lines bl' c.sp1 c.pf c.h.proof σ' d → WordAt d.dmem (c.argP + 8#64 + BitVec.ofNat 64 0) 8 c.ea.toNat ∧ WordAt d.dmem (c.argP + 16#64 + BitVec.ofNat 64 0) 8 c.ia.toNat := fun R ↦ by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]; exact (R.arg_words he).2
  refine H1.rustAllocR (i := 3803) hra hSi he W1.reach (n := 56 * gs.length) (al := 8) (by rw [W1.reg (v := b56) (by simp [toFa]) hb56, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (by rw [W1.reg (v := .lit 8) (by simp [toFa]) rfl]; rfl) ⟨3, rfl⟩
    (by omega) call3803 (fun st2 σ2 H2 e0 hr ↦ ?_) fun st2 σ2 H2 hne hal K2 B2 hre ↦ ?_
  · have hA := H2.run.arg_regs he
    refine H2.go hp he c.argRs [1, 2, 3] (vals [c.ea, c.ia]) (Host.addrOf (k + 411)).toBitVec (known := [(.rax, .lit 0)]) (walkOk.ex okFe) ⟨rfl, rfl, rfl, trivial⟩ ⟨hA _ (by simp [OCall.argRs]), hA _ (by simp [OCall.argRs]), hA _ (by simp [OCall.argRs]), trivial⟩
      (ap_ro (by simp [OCall.argRs]; decide)) ⟨e0, trivial⟩ ⟨(hws H2.run).1, (hws H2.run).2, trivial⟩ trivial ⟨argAl_ok0 c, argAl_ok c 8, argAl_ok c 16, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨(fun q h ↦ absurd h.choose_spec.1 List.not_mem_nil), trivial⟩
      ⟨fun st3 W _ ↦ .done _ ⟨.inl ⟨W.stop.1, ?_⟩, W.reach⟩, trivial⟩
    rw [W.regs (.rdi, .lit 8) (List.mem_singleton_self _)]
    exact (by decide : BitVec.ofNat 64 8 ≠ 0)
  generalize hob : reg st2.data .rax = ob at H2 hne hal
  have hnT : (BitVec.ofNat 64 gs.length).toNat = gs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hoB : (⟨BitVec.ofNat 64 gs.length, ob⟩ : VecHdr).block 56 = [(ob, 56 * gs.length)] := by
    rw [block_of fun e ↦ by have := congrArg BitVec.toNat e; rw [hnT] at this; change gs.length = 0 at this; omega]
    show [(ob, 56 * (BitVec.ofNat 64 gs.length).toNat)] = _
    rw [hnT]
  have hfb : foldBlk ⟨BitVec.ofNat 64 C, vP⟩ hd ⟨BitVec.ofNat 64 gs.length, ob⟩ = (ob, 56 * gs.length) :: (hd.block 24 ++ [(vP, 8 * C)]) := by unfold foldBlk; rw [hsB, hoB]; rfl
  have K12 : Ke c [.rbx] ((0, 16) :: toFa.fr ++ [(0, 16)]) (fun _ ↦ False) (fun _ ↦ False) σc σ2 st st2 := W1.andThen rfl (by simp [toFa]) (K2.ke [.rbx])
  have I2 := H.g.in_.keep he K12 (bl' := foldBlk ⟨BitVec.ofNat 64 C, vP⟩ hd ⟨BitVec.ofNat 64 gs.length, ob⟩) (by rw [hfb]; exact H2) fun _ _ _ _ ↦ ⟨id, id⟩
  have f2 := (K2.fw (W1.fws [(344, .ptr 0 104, c.l + BitVec.ofNat 64 104), (352, .ptr 0 456, c.l + BitVec.ofNat 64 456)] (by simp [toFa]) ⟨rfl, rfl, trivial⟩)).append (K12.fw (H.g.ws.append H.cnt))
  have hA := H2.run.arg_regs he
  refine H2.goW hp he c.argRs (vals [c.ea, c.ia]) (known := []) (walkOk.ex okFb) ⟨rfl, rfl, rfl, trivial⟩ rfl ⟨hA _ (by simp [OCall.argRs]), hA _ (by simp [OCall.argRs]), hA _ (by simp [OCall.argRs]), trivial⟩ (ap_ro (by simp [OCall.argRs]; decide)) trivial
    ⟨(hws H2.run).1, (hws H2.run).2, trivial⟩ ⟨argAl_ok0 c, argAl_ok c 8, argAl_ok c 16, trivial⟩ trivial trivial ⟨?_, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st3 H3 W3 ↦ .done _ (.inl ⟨⟨BitVec.ofNat 64 gs.length, ob⟩, σ2, ?_, ?_, ?_⟩), trivial⟩
  · dsimp only
    simp only [ev_cmp, ev_bin, ev_reg, env_reg, ev_lit, and_self_ap, hob]
    intro h
    exact hne (by simpa [CmpOp.apply, low] using h)
  · have K3 : Ke c [.rbx] [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σ2 σ2 st2 st3 := W3.kf (rs := [.rbx]) (by simp [toFb])
    have hbx := (K12.regs .rbx (by simp)).trans H.rbx
    have hB := (K12.blk he H.g.in_.at_.run (bl' := hd.block 24 ++ [(vP, 8 * C)]) (fun b hb ↦ List.mem_append_left _ hb) fun _ _ _ _ ↦ ⟨id, id⟩).trans
      (K3.blk he H2.run (bl' := hd.block 24 ++ [(vP, 8 * C)]) (fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb)) fun _ _ _ _ ↦ ⟨id, id⟩)
    exact ⟨I2.keep he K3 (bl' := foldBlk ⟨BitVec.ofNat 64 C, vP⟩ hd ⟨BitVec.ofNat 64 gs.length, ob⟩) (by rw [hfb]; exact H3) fun _ _ _ _ ↦ ⟨id, id⟩, K3.fw (f2.sub (by simp [foldWs])), (K3.regs .rbx (by simp)).trans hbx,
      W3.regs (.r13, .var 0) (by simp [toFb]), W3.regs (.rbp, .var 1) (by simp [toFb]), rfl, hsp, hj, by rw [← hj]; exact hle, by rw [← hj]; show _ ≤ (BitVec.ofNat 64 C).toNat ∧ (BitVec.ofNat 64 C).toNat ≤ 64; rw [hCt, hj]; exact ⟨H.g.v.le, hC.2⟩, hcap,
      H.g.grp.agree (vec_agree (hB.sub fun _ h ↦ List.mem_append_left _ h) (Nat.mul_le_mul_left _ hcap)), (H.g.v.same (hB.sub (by simp))).vals⟩
  · exact (W3.regs (.rax, .reg .rax) (by simp [toFb])).trans hob
  · exact (W3.regs (.rcx, .reg .rbx) (by simp [toFb])).trans ((K12.regs .rbx (by simp)).trans H.rbx)

/-- **The job's words and `IN_TASK`'s address**: `110` to `123`. -/
theorem fold_words (htls : TlsGetAddrSpec c.rt Si c.X.tb) (hplt : PltJmp "__tls_get_addr") (hSi : Fits c Si) (hp : Placed code k) (he : OEntry c) (H : FoldS k c lines inP hs hd ho [] gs 110 σc st) (rax : reg st.data .rax = ho.ptr)
    (rcx : reg st.data .rcx = BitVec.ofNat 64 gs.length) : Eventually (step1 Host.exe) (fun st' ↦ ∃ σ, At123 k c lines inP hs hd ho gs σ st') st := by
  refine H.in_.at_.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 123)).toBitVec (known := []) (walkOk.ex okFw) trivial trivial (ap_ro (by simp)) trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H.in_.at_ (ours0 rfl) (l := "__tls_get_addr@PLT") (j := 123) rfl rfl
  refine H1.tls htls hplt hSi he (W1.regs (.rdi, .label inTaskTlsIndexLabel) (by simp [toFw])) fun st2 σ2 H2 K2 B2 hax ↦ .done _ ⟨σ2, ?_, ?_, hax⟩
  · exact H.keep he (W1.andThen rfl (rs := [.rbx, .r13, .rbp]) (by simp [toFw]) (K2.ke [.rbx, .r13, .rbp])) (fun _ h ↦ h) H2 fun _ _ _ _ ↦ ⟨id, id⟩
  · refine K2.fw (W1.fws [(272, .reg .rcx, ho.cap), (280, .reg .rax, ho.ptr), (288, .lit 0, 0), (696, .reg .rax, ho.ptr), (160, .ptr 0 696, c.l + BitVec.ofNat 64 696), (168, .ptr 0 344, c.l + BitVec.ofNat 64 344), (416, .ptr 0 160, c.l + BitVec.ofNat 64 160)]
      (by simp [toFw]) ⟨rcx.trans H.cap.symm, rax, rfl, rax, rfl, rfl, rfl, trivial⟩)

/-- **From the scan's end to the folds' dispatch.** -/
theorem folds_head (hg : GrowOneAbortFor growOneSym 24 8 c.rt S) (hS : Fits c S) (hra : RustAllocSpec c.rt Si) (htls : TlsGetAddrSpec c.rt Si c.X.tb) (hplt : PltJmp "__tls_get_addr") (hSi : Fits c Si) (hp : Placed code k) (he : OEntry c)
    (H : At100 k c lines inP σc st ∨ ∃ vP C, At368 k c lines inP vP C σc st) : Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ hs hd ho gs σ, At123 k c lines inP hs hd ho gs σ st') st := by
  rcases H with H | ⟨vP, C, H⟩
  · exact (Eventually.bind (fold_none hp he H) fun st1 ⟨H1, a, b⟩ ↦ fold_words htls hplt hSi hp he H1 a b).mono fun st' ⟨σ, h⟩ ↦ .inl ⟨_, _, _, _, σ, h⟩
  · refine bindR (groups_run hg hS hp he H) fun st1 ⟨hd, gs, σ1, H1⟩ _ ↦ bindR (fold_alloc hra hSi hp he H1) fun st2 ⟨ho, σ2, H2, a, b⟩ _ ↦ ?_
    exact (fold_words htls hplt hSi hp he H2 a b).mono fun st' ⟨σ, h⟩ ↦ .inl ⟨_, _, _, _, σ, h⟩

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.folds_head
