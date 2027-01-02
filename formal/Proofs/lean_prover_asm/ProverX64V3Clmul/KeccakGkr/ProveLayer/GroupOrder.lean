module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.GroupCounts
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.GroupCounts
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# `prove_layer`: the positions of a group, bucket by bucket (x86-64)

- `copy_run`: from directive `436` to `442`: the next slots, in the frame, start as the buckets' starts;
- `order_run`: from `442` to `465`: each position is at the next slot of its digit, `orderOf`. The digit indexes the frame: one walk for each of its `256` values.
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

/-! ## The walks -/

/-- A walk's check. -/
def walkOk (cuts : List Nat) (i : Nat) (S : SState) (dead : List (SBool × Bool)) (Ts : List To) : Bool :=
  match run Rows.layerCode jumpTargets cuts i S with
  | some lv => lv.all fun lf ↦ deadLf dead lf || Ts.any (·.ok lf)
  | none => false

/-- To `memcpy`. -/
def cpS : SState := vS [8] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label "memcpy"⟩] [] [(.label "memcpy@GOTPCREL", 1, 0)]
def toCp : To where
  stop := .call "memcpy" 439
  rsp := 8
  regs := same [.rsi, .r13, .r14, .r15, .rbx] ++ [(.rdi, .ptr 0 11472), (.rdx, .lit 514)]
def cpT : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [] [] []))
def toCpT : To where
  stop := .at 442
  regs := same [.r13, .r14, .r15, .rbx] ++ [(.rax, .lit 12800), (.rcx, .lit 0)]

/-- The next slot of the digit. -/
def orX : Sym := .un (.zext .W16) .W32 (.un (.bytes 0 2) .W64 (.var 1))
/-- The digit `v` at region `1`, its next slot `var 1` in the frame, the slot at region `2`. -/
def orS (v : Nat) (o : Int) : SState :=
  withB [] (withV [] (vS [8, 2] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .lit v⟩, ⟨0, 11472 + 2 * v, 2, .var 1⟩] [] [(.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .rcx) (.lit 8)), 1, o), (slS .r14 orX, 2, 0)]))
def orDead : List (SBool × Bool) := [(.and (.not (.cmp .ult .W64 orX (.lit 1599))) (.not (.cmp .eq .W64 orX (.lit 1599))), true)]
def orR : List Reg64 := [.r13, .r14, .r15, .rbx]
/-- What a position writes: `p` in the slot, the next slot after it. -/
def orW (v : Nat) (p : Sym) : List (Nat × Nat × Nat × Sym) := [(2, 0, 2, .un .trunc .W16 p), (0, 11472 + 2 * v, 2, .un .trunc .W16 (.bin .add .W32 orX (.lit 1)))]
def toOa (v : Nat) : To where
  stop := .at 452
  regs := same (.rax :: .rcx :: orR)
  hp := [(2, [(0, 2)])]
  fr := [(11472 + 2 * v, 11474 + 2 * v)]
  more := wrote (orW v (.reg .rcx))
def toOb (v j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same orR ++ [(.rax, .bin .add .W64 (.lit 18446744073709551600) (.reg .rax)), (.rcx, .bin .add .W64 (.lit 2) (.reg .rcx))]
  hp := [(2, [(0, 2)])]
  fr := [(11472 + 2 * v, 11474 + 2 * v)]
  conds := [(.not (.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551600) (.reg .rax)) (.lit 0)), b)]
  more := wrote (orW v (.un .trunc .W32 (.bin .add .W64 (.reg .rcx) (.lit 1))))

end

public section

sym_walk kcp := run Rows.layerCode jumpTargets [] 436 cpS
sym_walk kcpT := run Rows.layerCode jumpTargets [442] 439 cpT

theorem okcp : ∃ lv, run Rows.layerCode jumpTargets [] 436 cpS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toCp].any (·.ok lf)) = true := ⟨_, kcp, by heavy_decide⟩
theorem okcpT : ∃ lv, run Rows.layerCode jumpTargets [442] 439 cpT = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toCpT].any (·.ok lf)) = true := ⟨_, kcpT, by heavy_decide⟩

theorem okorA : (List.range 256).all (fun v ↦ walkOk [452, 9367, 9372] 442 (orS v 0) orDead [toOa v]) = true := by decide +kernel
theorem okorB : (List.range 256).all (fun v ↦ walkOk [442, 465, 9367, 9372] 452 (orS v (-8)) orDead [toOb v 442 true, toOb v 465 false]) = true := by decide +kernel

theorem walkOk.ex {cuts : List Nat} {i : Nat} {S : SState} {dead : List (SBool × Bool)} {Ts : List To} (h : walkOk cuts i S dead Ts = true) :
    ∃ lv, run Rows.layerCode jumpTargets cuts i S = some lv ∧ lv.all (fun lf ↦ deadLf dead lf || Ts.any (·.ok lf)) = true := by
  unfold walkOk at h
  split at h
  · next lv e => exact ⟨lv, e, h⟩
  · cases h

theorem call438 : (438, some "memcpy@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel

section
variable [Host] {k S : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc σ' : RtState} {st st' s : MachineState} {g r ro : BitVec 64} {B : Region} {ds : Nat → Nat}

/-! ## The frame's part -/

omit [Host] in
/-- A copied byte. -/
theorem copy_get {d d0 : DataMem} {a b : BitVec 64} {n : Nat} (h : BytesAt d a (NativeRustcX64.bytesOf d0 b n)) (hs : Mapped d0 b n) {i : Nat} (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = d0.get? (b + BitVec.ofNat 64 i) := by
  rw [h i (by simpa [NativeRustcX64.bytesOf] using hi)]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hs i hi)
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hy, Option.getD_some]

omit [Host] in
/-- Wider ranges of the frame. -/
theorem Ke.cover [Kraken.Labels] {rs : List Reg64} {dr dr' : List (Nat × Nat)} {G D : BitVec 64 → Prop} {σ0 σ1 : RtState} {s0 s1 : MachineState} (h : Ke c rs dr G D σ0 σ1 s0 s1) (hl : (0, 16) ∈ dr')
    (hd : ∀ ab ∈ dr, ∃ ab' ∈ dr', ab'.1 ≤ ab.1 ∧ ab.2 ≤ ab'.2) : Ke c rs dr' G D σ0 σ1 s0 s1 :=
  ⟨h.regs, let L := h.lst
    ⟨L.fr, L.off, L.rsp, L.df, L.rbp, L.stk, L.rt, L.keep, hl, fun j hj ho ↦ L.frame j hj fun ab hab hj' ↦ by
      obtain ⟨ab', h1, h2, h3⟩ := hd ab hab
      exact ho ab' h1 ⟨Nat.le_trans h2 hj'.1, Nat.lt_of_lt_of_le hj'.2 h3⟩, L.hole⟩⟩

/-- No step is a stretch. -/
theorem Ke.start {i : Nat} (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc i st) (rs : List Reg64) {dr : List (Nat × Nat)} {D : BitVec 64 → Prop} (h : (0, 16) ∈ dr) :
    Ke c rs dr (fun _ ↦ False) D σc σc st st :=
  ((Ke.refl he H rs).cover h fun _ hab ↦ ⟨(0, 16), h, List.mem_singleton.mp hab ▸ ⟨Nat.le_refl _, Nat.le_refl _⟩⟩).mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h.elim

omit [Host] in
/-- A part of the frame is not the caller's. -/
theorem Ke.dropFr [Kraken.Labels] (he : LEntry c) {rs : List Reg64} {dr : List (Nat × Nat)} {G : BitVec 64 → Prop} {σ0 σ1 : RtState} {s0 s1 : MachineState} {o n : Nat} (ho : o + n ≤ 74480)
    (h : Ke c rs dr G (InRange (c.l + BitVec.ofNat 64 o) n) σ0 σ1 s0 s1) : Ke c rs dr G (fun _ ↦ False) σ0 σ1 s0 s1 :=
  ⟨h.regs, h.lst.sub fun _ hq ↦ ⟨hq.1, hq.2.1, fun h ↦ hq.1.2.2 (he.frameOk.1.frame_stk (inRange_sub h ho))⟩⟩

omit [Host] in
theorem Kp.ke [Kraken.Labels] {dr : List (Nat × Nat)} {G D : BitVec 64 → Prop} {σ0 σ1 : RtState} {s0 s1 : MachineState} (h : Kp c σ0 dr G D σ1 s0 s1) (rs : List Reg64) (hr : (rs.all calleeSaved) = true := by rfl) : Ke c rs dr G D σ0 σ1 s0 s1 :=
  ⟨fun r h' ↦ h.regs r (List.all_eq_true.mp hr r h'), h.lst⟩

omit [Host] in
/-- An array in the frame. -/
theorem Arr.fr [Kraken.Labels] {w n o q : Nat} {f : Nat → Nat} {X : BitVec 64 → Prop} {dr : List (Nat × Nat)} {m0 m : MachineData} (h : Arr w m0.dmem (c.l + BitVec.ofNat 64 o) n f) (L : LSt c.dc q X dr m0 σ' m) (ho : o + w * n ≤ 74480)
    (hoff : ∀ ab ∈ dr, ab.2 ≤ o ∨ o + w * n ≤ ab.1) : Arr w m.dmem (c.l + BitVec.ofNat 64 o) n f := h.agree fun j hj ↦ by
  rw [Prove.add_add_ofNat]
  exact L.frame _ (by omega) fun ab hab hq ↦ by have := hoff ab hab; omega

/-- **What a walk to a call and the call keep.** -/
theorem Went.andThen {env : Env} {T : To} {st2 : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') (hp : T.hp = []) {rs : List Reg64} {dr : List (Nat × Nat)} {G D : BitVec 64 → Prop} (h : ∀ r ∈ rs, (r, Sym.reg r) ∈ T.regs)
    (h' : Ke c rs dr G D σc σ' st' st2) (e : ∀ r, env.regs r = NativeRustcX64.reg st.data r := by intro r; rfl) : Ke c rs ((0, 16) :: T.fr ++ dr) G D σc σ' st st2 := by
  refine ⟨fun r hr ↦ (h'.regs r hr).trans ((W.regs _ (h r hr)).trans (e r)), ?_⟩
  refine LSt.trans (W.lst.sub fun q hq ↦ ⟨hq.1, id, heap0 hp⟩) (h'.lst.sub fun q hq ↦ ?_)
  have h1 := W.lst.keep q ⟨hq.1, id, heap0 hp⟩
  exact ⟨⟨h1.2.1, h1.2.2, hq.1.2.2⟩, hq.2.1, hq.2.2⟩

/-- What a walk keeps, in wider ranges of the frame. -/
theorem Went.kc {env : Env} {T : To} (W : Went k c lines bl sp' pf' pv σc env T st st') {rs : List Reg64} {dr : List (Nat × Nat)} {D : BitVec 64 → Prop} (hr : T.rsp = 16) (h : ∀ r ∈ rs, (r, Sym.reg r) ∈ T.regs) (hl : (0, 16) ∈ dr)
    (hf : ∀ ab ∈ T.fr, ∃ ab' ∈ dr, ab'.1 ≤ ab.1 ∧ ab.2 ≤ ab'.2) (hD : ∀ q, T.Heap env q → D q) (e : ∀ r, env.regs r = NativeRustcX64.reg st.data r := by intro r; rfl) : Ke c rs dr (fun _ ↦ False) D σc σc st st' :=
  ((W.ke hr h e).cover hl fun ab hab ↦ (List.mem_cons.mp hab).elim (fun h ↦ ⟨_, hl, h ▸ ⟨Nat.le_refl _, Nat.le_refl _⟩⟩) (hf ab)).mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) hD

/-- **The copy of the starts.** -/
theorem copy_run (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) (Hs : AtL k c lines bl sp' pf' pv σc 436 s) (hb : B ∈ bl) (hr : Sub B r 514) (rsi : reg s.data .rsi = r) {f : Nat → Nat} (hA : Arr 2 s.data.dmem r 257 f) :
    Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 442 st' ∧ Ke c orR [(0, 16), (11472, 11986)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st' ∧ reg st'.data .rax = 12800#64 ∧ reg st'.data .rcx = 0#64 ∧
      Arr 2 st'.data.dmem (c.l + BitVec.ofNat 64 11472) 257 f) s := by
  have g := Hs.got he (f := "memcpy") (by decide)
  have hl := he.l_ok
  have hrl := (rspOf c.m0).isLt
  refine Hs.go hp he [(gotAddr "memcpy", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 439)).toBitVec (known := []) okcp ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial ⟨got_al "memcpy" (r := 1) (by decide) rfl, trivial⟩ trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he Hs (ours0 rfl) (l := "memcpy") (j := 439) rfl rfl
  have R1 := hr.reg he H1.run hb (o := 0) (m := 514) (by decide) (by decide)
  rw [show r + BitVec.ofNat 64 0 = r from BitVec.add_zero _] at R1
  have hA1 : Arr 2 st1.data.dmem r 257 f := hA.agree fun j hj ↦ Hs.run.block_keep he hb W1.lst (hr.at hj (Hs.run.block_reg he hb).2.2.1) id (heap0 rfl)
  have hnw : NoWrap (c.l + BitVec.ofNat 64 11472) 514 := by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  refine H1.memcpy L he W1.reach (p := c.l + BitVec.ofNat 64 11472) (a := r) (n := 514) (W1.reg (v := .ptr 0 11472) (by simp [toCp]) rfl) (W1.sam rsi (by simp [toCp, same])) (by rw [W1.reg (r := .rdx) (v := .lit 514) (by simp [toCp]) rfl]; rfl)
    (by decide) hnw R1.2.1 R1.2.2.1 (apart_of_off R1.2.2.1 hnw (by decide) (by decide) fun q h1 h2 ↦ R1.2.2.2 q h1 (inRange_sub h2 (by decide))) (dr := [(0, 16), (11472, 11986)]) (fun q hq ↦ ?_) (List.mem_cons_self ..) fun st2 H2 K2 hB _ ↦ ?_
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact .inl ⟨(11472, 11986), by simp, 11472 + i, by omega, by omega, by show 11472 ≤ _; omega, by show _ < 11986; omega, by rw [Prove.add_add_ofNat]⟩
  have hA2 : Arr 2 st2.data.dmem (c.l + BitVec.ofNat 64 11472) 257 f := hA1.move fun j hj ↦ copy_get hB R1.2.1 (by omega)
  refine H2.goW hp he [] (fun _ ↦ 0) okcpT trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun st3 H3 W3 ↦ .done _ ⟨H3, ?_, W3.reg (v := .lit 12800) (by simp [toCpT]) rfl,
    W3.reg (v := .lit 0) (by simp [toCpT]) rfl, ?_⟩, trivial⟩
  · have K2' := ((K2.ke orR).dropFr he (by decide)).tt (W3.kc (rs := orR) rfl (by simp [toCpT, same, orR]) (by simp) (fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ absurd h (heap0 rfl))
    exact (W1.andThen rfl (by simp [toCp, same, orR]) K2').cover (by simp) fun ab hab ↦ ⟨ab, by simpa [toCp] using hab, Nat.le_refl _, Nat.le_refl _⟩
  · exact hA2.fr W3.lst (by decide) fun ab hab ↦ by
      obtain rfl := List.mem_singleton.mp hab
      exact .inl (by decide)

/-! ## The positions -/

/-- The regions and the variables of position `n`: its digit, its slot. -/
abbrev orRs (g ro : BitVec 64) (ds : Nat → Nat) (n : Nat) : List (BitVec 64 × Nat) := [(g + BitVec.ofNat 64 (8 * n), 8), (ro + BitVec.ofNat 64 (2 * (ordF ds n).2 (ds n)), 2)]
abbrev orVs (ds : Nat → Nat) (n : Nat) : Nat → BitVec 64 := vals [0, BitVec.ofNat 64 ((ordF ds n).2 (ds n))]

theorem orX_ap {env : Env} {x : Nat} (h : env.vars 1 = BitVec.ofNat 64 x) (hx : x < 65536) : orX.eval env = BitVec.ofNat 64 x := by
  unfold orX
  rw [ev_un, ev_un, ev_var, h, z16_ap hx]

omit [Host] in
theorem add32_ap {x : Nat} (h : x < 65535) : (BinOp.apply .add .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1)).toNat = x + 1 := by
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add, Width.bits]
  omega

/-- What one position writes. -/
theorem order_mem (he : LEntry c) {i : Nat} (H : AtL k c lines bl sp' pf' pv σc i st) (hb : B ∈ bl) (hr : Sub B ro 3200) {n : Nat} (hn : n < 1600) (hds : ∀ p, ds p < 256) (hN : Arr 2 st.data.dmem (c.l + BitVec.ofNat 64 11472) 257 (ordF ds n).2)
    (hO : Arr 2 st.data.dmem ro 1600 (ordF ds n).1) {T : To} {p : Sym} (h1 : T.hp = [(2, [(0, 2)])]) (h2 : T.more = wrote (orW (ds n) p)) (h3 : T.fr = [(11472 + 2 * ds n, 11474 + 2 * ds n)])
    (W : Went k c lines bl sp' pf' pv σc (VEnv st.data c.dc (orRs g ro ds n) [1] (orVs ds n)) T st st') (hp : (p.eval (VEnv st.data c.dc (orRs g ro ds n) [1] (orVs ds n))).toNat = n) :
    Arr 2 st'.data.dmem (c.l + BitVec.ofNat 64 11472) 257 (ordF ds (n + 1)).2 ∧ Arr 2 st'.data.dmem ro 1600 (ordF ds (n + 1)).1 := by
  have hv := hds n
  have hx := ordF_next hds hn
  rw [ordF_succ]
  constructor
  · refine hN.set ?_ fun j hj h ↦ ?_
    · rw [Prove.add_add_ofNat]
      refine W.wr h2 (r := 0) (.tail _ (.head _)) (b := c.l) (sz := 74480) rfl (by omega) ?_ (by omega)
      rw [ev_un, t16_ap, ev_bin, orX_ap rfl (by omega), ev_lit, add32_ap (by omega)]
      omega
    · rw [Prove.add_add_ofNat]
      refine W.lst.frame _ (by omega) fun ab hab hq ↦ ?_
      rw [h3] at hab
      rcases List.mem_cons.mp hab with rfl | hab
      · dsimp only at hq
        omega
      · obtain rfl := List.mem_singleton.mp hab
        dsimp only at hq
        omega
  · refine hO.set ?_ fun j hj h ↦ W.off he H.run hb hr h1 (o := 2 * (ordF ds n).2 (ds n)) (m := 2) rfl (by omega) (by omega) h
    have := W.wr h2 (r := 2) (.head _) (b := ro + BitVec.ofNat 64 (2 * (ordF ds n).2 (ds n))) (sz := 2) rfl (by decide) (x := n) ?_ (by omega)
    · rw [BitVec.add_zero] at this
      exact this
    · rw [ev_un, t16_ap, hp]
      omega

/-- **The positions**, two a turn. -/
theorem order_run (hp : Placed Rows.layerCode k) (he : LEntry c) (Hs : AtL k c lines bl sp' pf' pv σc 442 s) (hg : (g, 12800) ∈ bl) (hb : B ∈ bl) (hne : B ≠ (g, 12800)) (hr : Sub B ro 3200) (hds : ∀ p, ds p < 256)
    (hD : Arr 8 s.data.dmem g 1600 ds) (r13 : reg s.data .r13 = g) (r14 : reg s.data .r14 = ro) :
    ∀ m i, m + 1 + i = 800 → ∀ st, AtL k c lines bl sp' pf' pv σc 442 st → Ke c orR [(0, 16), (11472, 11986)] (fun _ ↦ False) (InRange ro 3200) σc σc s st → reg st.data .rax = BitVec.ofNat 64 (12800 - 16 * i) →
      reg st.data .rcx = BitVec.ofNat 64 (2 * i) → Arr 2 st.data.dmem (c.l + BitVec.ofNat 64 11472) 257 (ordF ds (2 * i)).2 → Arr 2 st.data.dmem ro 1600 (ordF ds (2 * i)).1 →
      Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 465 st' ∧ Ke c orR [(0, 16), (11472, 11986)] (fun _ ↦ False) (InRange ro 3200) σc σc s st' ∧
        Arr 2 st'.data.dmem ro 1600 (ProverAsm.Model.KeccakGkr.Callees.orderOf ds)) st := by
  have hsg : Sub (g, 12800) g 12800 := Sub.refl _
  have hR0 : ∀ q, InRange ro 3200 q → InRange B.1 B.2 q := fun q hq ↦ hr.inR (o := 0) (m := 3200) (by decide) (by rw [show ro + BitVec.ofNat 64 0 = ro from BitVec.add_zero _]; exact hq)
  -- the digits stay
  have hDt : ∀ {st : MachineState}, Ke c orR [(0, 16), (11472, 11986)] (fun _ ↦ False) (InRange ro 3200) σc σc s st → Arr 8 st.data.dmem g 1600 ds := fun K ↦ hD.agree fun j hj ↦
    (K.blk he Hs.run (bl' := [(g, 12800)]) (fun b h ↦ List.mem_singleton.mp h ▸ hg) fun b h q hq ↦ ⟨id, fun hq' ↦ Hs.run.blk_off he hb hg hne (List.mem_singleton.mp h ▸ hq) (hR0 q hq')⟩) _ (List.mem_singleton_self _) _ (inRange_of_lt _ (by omega))
  -- one half of a turn
  have half : ∀ {i n st}, AtL k c lines bl sp' pf' pv σc i st → Ke c orR [(0, 16), (11472, 11986)] (fun _ ↦ False) (InRange ro 3200) σc σc s st → n < 1600 → Arr 2 st.data.dmem (c.l + BitVec.ofNat 64 11472) 257 (ordF ds n).2 →
      AllOf (Reg1 c.dc st.data) (orRs g ro ds n) ∧ Apart (ro + BitVec.ofNat 64 (2 * (ordF ds n).2 (ds n))) 2 (g + BitVec.ofNat 64 (8 * n)) 8 ∧
        AllOf (fun w : Write ↦ WordAt st.data.dmem ((VEnv st.data c.dc (orRs g ro ds n) [1] (orVs ds n)).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (VEnv st.data c.dc (orRs g ro ds n) [1] (orVs ds n))).toNat)
          [⟨1, 0, 8, .lit (ds n)⟩, ⟨0, 11472 + 2 * ds n, 2, .var 1⟩] ∧
        (slS .r14 orX).eval (VEnv st.data c.dc (orRs g ro ds n) [1] (orVs ds n)) = ro + BitVec.ofNat 64 (2 * (ordF ds n).2 (ds n)) + BitVec.ofInt 64 0 ∧
        AllOf (fun p : SBool × Bool ↦ p.1.eval (VEnv st.data c.dc (orRs g ro ds n) [1] (orVs ds n)) ≠ p.2) orDead := by
    intro i n st H K hn hN
    have hv := hds n
    have hx := ordF_next hds hn
    have r14' := (K.regs .r14 (by simp [orR])).trans r14
    have ex : orX.eval (VEnv st.data c.dc (orRs g ro ds n) [1] (orVs ds n)) = BitVec.ofNat 64 ((ordF ds n).2 (ds n)) := orX_ap rfl (by omega)
    refine ⟨⟨hsg.reg he H.run hg (by decide) (by omega), hr.reg he H.run hb (by decide) (by omega), trivial⟩, hr.apart he H.run hb hg hne hsg (by decide) (by decide) (by omega) (by omega), ⟨?_, ?_, trivial⟩, ?_, ⟨?_, trivial⟩⟩
    · show WordAt _ (g + BitVec.ofNat 64 (8 * n) + 0#64) 8 (BitVec.ofNat 64 (ds n)).toNat
      rw [BitVec.add_zero, n64 (n := 256) hv]
      exact hDt K n hn
    · show WordAt _ (c.l + BitVec.ofNat 64 (11472 + 2 * ds n)) 2 (BitVec.ofNat 64 ((ordF ds n).2 (ds n))).toNat
      rw [n64 (n := 1600) hx, ← Prove.add_add_ofNat]
      exact hN _ (by omega)
    · unfold slS
      ev [r14', ex]
      rw [ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_ofInt_zero, Nat.mul_comm]
    · dsimp only
      ev [ex]
      simp
      omega
  have hin : ∀ n < 1600, ∀ {T : To} {st : MachineState}, T.hp = [(2, [(0, 2)])] → ∀ q, T.Heap (VEnv st.data c.dc (orRs g ro ds n) [1] (orVs ds n)) q → InRange ro 3200 q :=
    fun n hn T st h q hq ↦ inRange_sub (heap1 h rfl hq) (by have := ordF_next hds hn; omega)
  have hos : ∀ n < 1600, ∀ {T : To} {st : MachineState}, T.hp = [(2, [(0, 2)])] → ∀ q, T.Heap (VEnv st.data c.dc (orRs g ro ds n) [1] (orVs ds n)) q → Ours c bl q :=
    fun n hn T st h q hq ↦ .inr ⟨_, hb, hR0 q (hin n hn h q hq)⟩
  have hfr : ∀ n, ∀ ab ∈ [(11472 + 2 * ds n, 11474 + 2 * ds n)], ∃ ab' ∈ [(0, 16), (11472, 11986)], ab'.1 ≤ ab.1 ∧ ab.2 ≤ ab'.2 := fun n ab h ↦ by
    obtain rfl := List.mem_singleton.mp h
    have := hds n
    exact ⟨(11472, 11986), by simp, by show 11472 ≤ _; omega, by show _ ≤ 11986; omega⟩
  intro m
  induction m with
  | zero | succ m ih => ?_
  all_goals
    intro i hi st H K rax rcx hN hO
    have r13' := (K.regs .r13 (by simp [orR])).trans r13
    obtain ⟨p1, p2, p3, p5, p6⟩ := half (n := 2 * i) H K (by omega) hN
    refine H.goW hp he (orRs g ro ds (2 * i)) (orVs ds (2 * i)) (walkOk.ex (List.all_eq_true.mp okorA _ (List.mem_range.mpr (hds (2 * i))))) ⟨rfl, rfl, trivial⟩ rfl p1 (ap_two p2) trivial p3 ⟨?_, p5, trivial⟩ trivial trivial p6
      ⟨hos _ (by omega) rfl, trivial⟩ ⟨fun st1 H1 W1 ↦ ?_, trivial⟩
    · show (Sym.bin _ _ _ _).eval _ = g + BitVec.ofNat 64 (8 * (2 * i)) + BitVec.ofInt 64 0
      ev [r13', rcx]
      rw [ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_ofInt_zero, Nat.mul_comm]
    have K1 := K.tt (W1.kc (rs := orR) rfl (by simp [toOa, same, orR]) (by simp) (hfr _) (hin _ (by omega) rfl))
    have rax1 : reg st1.data .rax = BitVec.ofNat 64 (12800 - 16 * i) := W1.sam rax (by simp [toOa, same])
    have rcx1 : reg st1.data .rcx = BitVec.ofNat 64 (2 * i) := W1.sam rcx (by simp [toOa, same])
    obtain ⟨hN1, hO1⟩ := order_mem he H hb hr (by omega) hds hN hO rfl rfl rfl W1 (by rw [ev_reg, env_reg, rcx, n64 (n := 1600) (by omega)])
    have r13'' := (K1.regs .r13 (by simp [orR])).trans r13
    obtain ⟨p1, p2, p3, p5, p6⟩ := half (n := 2 * i + 1) H1 K1 (by omega) hN1
    refine H1.goW hp he (orRs g ro ds (2 * i + 1)) (orVs ds (2 * i + 1)) (walkOk.ex (List.all_eq_true.mp okorB _ (List.mem_range.mpr (hds (2 * i + 1))))) ⟨rfl, rfl, trivial⟩ rfl p1 (ap_two p2) trivial p3 ⟨?_, p5, trivial⟩ trivial trivial p6
      ⟨hos _ (by omega) rfl, hos _ (by omega) rfl, trivial⟩ ?_
    · show (Sym.bin _ _ _ _).eval _ = g + BitVec.ofNat 64 (8 * (2 * i + 1)) + BitVec.ofInt 64 (-8)
      ev [r13'', rcx1]
      rw [ProverX64V3Clmul.Trace.add_apply, show BitVec.ofInt 64 (-8) = BitVec.ofNat 64 (2 ^ 64 - 8) by decide, Prove.add_add_ofNat]
      refine congrArg (g + ·) ?_
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have mem2 : ∀ {j b} {st' : MachineState}, Went k c lines bl sp' pf' pv σc (VEnv st1.data c.dc (orRs g ro ds (2 * i + 1)) [1] (orVs ds (2 * i + 1))) (toOb (ds (2 * i + 1)) j b) st1 st' →
        Ke c orR [(0, 16), (11472, 11986)] (fun _ ↦ False) (InRange ro 3200) σc σc s st' ∧ Arr 2 st'.data.dmem (c.l + BitVec.ofNat 64 11472) 257 (ordF ds (2 * (i + 1))).2 ∧ Arr 2 st'.data.dmem ro 1600 (ordF ds (2 * (i + 1))).1 := fun W ↦
      ⟨K1.tt (W.kc (rs := orR) rfl (by simp [toOb, same, orR]) (by simp) (hfr _) (hin _ (by omega) rfl)), order_mem (n := 2 * i + 1) he H1 hb hr (by omega) hds hN1 hO1 rfl rfl rfl W (by
        rw [ev_un, ev_bin, ev_reg, env_reg, rcx1, ev_lit, ProverX64V3Clmul.Trace.add_ofNat_apply, trunc_ap (a := 2 * i + 1) (by omega), n64 (x := 2 * i + 1) (n := 1600) (by omega)])⟩
    have hc : ∀ {j b} {st' : MachineState}, Went k c lines bl sp' pf' pv σc (VEnv st1.data c.dc (orRs g ro ds (2 * i + 1)) [1] (orVs ds (2 * i + 1))) (toOb (ds (2 * i + 1)) j b) st1 st' →
        reg st'.data .rax = BitVec.ofNat 64 (12800 - 16 * (i + 1)) ∧ b = !decide (12800 - 16 * (i + 1) = 0) := fun {j b st'} W ↦ by
      have e : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (BitVec.ofNat 64 (12800 - 16 * i)) = BitVec.ofNat 64 (12800 - 16 * (i + 1)) := by
        rw [ProverX64V3Clmul.Trace.add_ofNat_apply]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      refine ⟨W.reg (v := .bin .add .W64 (.lit 18446744073709551600) (.reg .rax)) (by simp [toOb]) (by rw [ev_bin, ev_lit, ev_reg, env_reg, rax1, e]), ?_⟩
      have := W.conds _ (List.mem_singleton_self _)
      dsimp only at this
      rw [← this, ev_not, ev_cmp, ev_bin, ev_lit, ev_reg, env_reg, rax1, e, ev_lit, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
  · refine ⟨fun st' _ W ↦ ?_, fun st' H' W ↦ ?_, trivial⟩
    · have := (hc W).2
      simp at this
      omega
    · obtain ⟨k1, -, k3⟩ := mem2 W
      rw [show 2 * (i + 1) = keccakBits by rw [bits1600]; omega, ordF_all] at k3
      exact .done _ ⟨H', k1, k3⟩
  · refine ⟨fun st' H' W ↦ ?_, fun st' _ W ↦ ?_, trivial⟩
    · obtain ⟨k1, k2, k3⟩ := mem2 W
      exact ih (i + 1) (by omega) st' H' k1 (hc W).1 (W.reg (v := .bin .add .W64 (.lit 2) (.reg .rcx)) (by simp [toOb]) (by rw [ev_bin, ev_lit, ev_reg, env_reg, rcx1, ProverX64V3Clmul.Trace.add_ofNat_apply]; congr 1; omega)) k2 k3
    · have := (hc W).2
      simp at this
      omega

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.copy_run
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.order_run
