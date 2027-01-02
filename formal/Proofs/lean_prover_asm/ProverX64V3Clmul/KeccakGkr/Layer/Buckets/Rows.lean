module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Pay
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowVal
import ProverAsm.Heavy

/-!
# A digit's nibble sums on the machine (x86-64)

`Groups::add_rows` per digit `d`: the sums of the `256` buckets by their low and high nibbles.

- `Grp`: the groups' tables. `DigR`: a digit's registers. `VAt`: a payload in six registers. `LowAt`, `HiAt`: the nibble sums in the frame.
- `bkt_step`: a bucket's sum (`bucketW`). `sum_step`: `lowStep`. `hi_step`, `hi_loop`: the sixteen high nibbles (`lowHighW`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Runtime.X64 (Conf)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverAsm.Model.KeccakGkr.Callees

@[expose] public section

/-- **The groups' tables**: `order` at `oa`, `starts` at `sa`, `24` digits each. -/
structure Grp [Host] (L : Lay) (S' : Nat) (C : Conf) (d0 : DataMem) (oa sa : BitVec 64) (ord st : ℕ → ℕ → ℕ) : Prop where
  ro : Rg L S' C d0 oa 76800
  rs : Rg L S' C d0 sa 12336
  o : ∀ dg < 24, ∀ p < 1600, wordOf d0 (oa + BitVec.ofNat 64 (3200 * dg + 2 * p)) 2 = ord dg p
  s : ∀ dg < 24, ∀ v < 257, wordOf d0 (sa + BitVec.ofNat 64 (514 * dg + 2 * v)) 2 = st dg v
  ok : ∀ dg < 24, (∀ v < 256, st dg v ≤ st dg (v + 1)) ∧ st dg 256 ≤ 1600 ∧ ∀ p < 1600, ord dg p < 1600

/-- **The registers in digit `dg`.** -/
structure DigR (L : Lay) (oa sa rb : BitVec 64) (dg : Nat) (m : MachineData) : Prop where
  rbp : reg m .rbp = rb
  r12 : reg m .r12 = L.pl
  r13 : reg m .r13 = L.pl
  r14 : reg m .r14 = BitVec.ofNat 64 1
  rbx : reg m .rbx = oa + BitVec.ofNat 64 (3200 * dg)
  r15 : reg m .r15 = sa + BitVec.ofNat 64 (514 * dg)

/-- **The payload `p` in the registers `l`.** -/
def VAt (l : List RegMm) (m : MachineData) (p : Part) : Prop := ∀ w < 24, lane64 (m.zmms.get512 (l.getD (w / 4) .mm0)) (w % 4) = BitVec.ofNat 64 (p w)

/-- The low nibbles' sums, from `RSP + 1280`. -/
def LowAt (L : Lay) (lo : ℕ → Part) (d : DataMem) : Prop := ∀ l < 16, ∀ w < 24, L.w d 0 (1280 + 192 * l + 8 * w) = BitVec.ofNat 64 (lo l w)

/-- The first `n` high nibbles' sums, from `RSP + 7648`. -/
def HiAt (L : Lay) (hi : ℕ → Part) (n : Nat) (d : DataMem) : Prop := ∀ h < n, ∀ w < 24, L.w d 0 (7648 + 192 * h + 8 * w) = BitVec.ofNat 64 (hi h w)

/-- The registers but those of `l` and RSP are kept. -/
def Kr (l : List Reg64) (m m' : MachineData) : Prop := ∀ g, g ≠ .rsp → l.contains g = false → reg m' g = reg m g

end

public section

theorem Grp.st_le [Host] {L : Lay} {S' : Nat} {C : Conf} {d0 : DataMem} {oa sa : BitVec 64} {ord st : ℕ → ℕ → ℕ} (G : Grp L S' C d0 oa sa ord st) {dg : Nat} (hd : dg < 24) :
    ∀ n v, v + n = 256 → st dg v ≤ 1600
  | 0, v, h => by obtain rfl : v = 256 := by omega
                  exact (G.ok dg hd).2.1
  | n + 1, v, h => Nat.le_trans ((G.ok dg hd).1 v (by omega)) (G.st_le hd n (v + 1) (by omega))

theorem DigR.keep {L : Lay} {oa sa rb : BitVec 64} {dg : Nat} {m m' : MachineData} (h : DigR L oa sa rb dg m) {l : List Reg64} (hk : Kr l m m')
    (hl : ([Reg64.rbp, .r12, .r13, .r14, .rbx, .r15].all fun g ↦ !l.contains g) = true) : DigR L oa sa rb dg m' := by
  have e : ∀ g ∈ [Reg64.rbp, .r12, .r13, .r14, .rbx, .r15], reg m' g = reg m g := fun g hg ↦ hk g (by rintro rfl; simp at hg) (by
    have := List.all_eq_true.1 hl g hg
    simpa using this)
  exact ⟨(e _ (by simp)).trans h.rbp, (e _ (by simp)).trans h.r12, (e _ (by simp)).trans h.r13, (e _ (by simp)).trans h.r14, (e _ (by simp)).trans h.rbx,
    (e _ (by simp)).trans h.r15⟩

theorem partAdd_comm (a b : Part) : partAdd a b = partAdd b a := funext fun _ ↦ Nat.xor_comm _ _

section
variable [Host] {L : Lay} {S' k : Nat} {C : Conf} {d0 : DataMem} {oa sa rb : BitVec 64} {ord st : ℕ → ℕ → ℕ}
variable {T : Tp} {rs : List Rk} {ret : BitVec 64} {m : MachineData} {lf : Leaf} {sx : MachineState}

theorem Lf.kr (h : Lf k T L rs ret m lf sx) {l : List Reg64} (hk : keepBut lf.S l = true) : Kr l m sx.data := fun g hg hl ↦ by
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hk).2 g (mem_allRegs g)
  simp only [hl, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at this
  exact h.reg (this.resolve_left fun e ↦ hg (Reg64.eq_of_beq e))

omit [Host] in
theorem keepBut_rsp {S : SState} {l : List Reg64} (hk : keepBut S l = true) : S.reg .rsp = some (.ptr 0 0) := by
  simpa using (Bool.and_eq_true_iff.1 hk).1

/-- A word of a payload in registers, after a walk. -/
theorem Lf.vat (h : Lf k T L rs ret m lf sx) {l : List RegMm} (hk : vKn lf.S l = true) (hl : l.length = 6) {w : Nat} (hw : w < 24) :
    lane64 (sx.data.zmms.get512 (l.getD (w / 4) .mm0)) (w % 4) = (vW lf.S l w).eval (T.env L rs m ret) := by
  have hm : l.getD (w / 4) .mm0 ∈ l := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  obtain ⟨ls, e⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hk _ hm)
  rw [h.lane e (by omega), vW, e]
  rfl

/-- A walk's end, its registers by `keepBut`. -/
theorem Lf.at' (h : Lf k T L rs ret m lf sx) {i : Nat} (hs : lf.stop = .at i) {l : List Reg64} (hk : keepBut lf.S l = true) (hdf : m.df = false) (hl : Live L S' d0 m.dmem)
    {lim : List (Nat × Nat × Nat)} (hc : Chg L S' lim m.dmem sx.data.dmem) (hlim : LimOk lim) : At L S' k d0 i sx := h.at hs (keepBut_rsp hk) hdf hl hc hlim

omit [Host] in
theorem limNil_ok : LimOk [] := fun _ h ↦ (nomatch h)

/-! ## A bucket -/

/-- **A payload added** (`616 → 616`, `574`). -/
theorem add_step (B : Body L S' C k d0) (G : Grp L S' C d0 oa sa ord st) {dg : Nat} (hd : dg < 24) {Pl : ℕ → Part} {i e : Nat} (hie : i < e) (he : e ≤ 1600)
    {s0 : MachineState} (h : At L S' k d0 616 s0) (dr : DigR L oa sa rb dg s0.data) (rdi : reg s0.data .rdi = BitVec.ofNat 64 (2 * i))
    (rsi : reg s0.data .rsi = BitVec.ofNat 64 (2 * e)) (hP : PayAt L Pl s0.data.dmem) {a b : Part} (ha : VAt vA s0.data a) (hb : VAt vB s0.data b) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 (if i + 1 = e then 574 else 616) s1 → Kr [.rdi, .r9] s0.data s1.data → reg s1.data .rdi = BitVec.ofNat 64 (2 * (i + 1)) →
      Chg L S' [] s0.data.dmem s1.data.dmem → VAt vA s1.data a → VAt vB s1.data (partAdd b (Pl (ord dg i))) → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  have hg := B.geo
  have hp := (G.ok dg hd).2.2 i (by omega)
  set p := ord dg i with hpd
  let rs : List Rk := [.fx (oa + BitVec.ofNat 64 (3200 * dg + 2 * i)) 2, .pl 1 (192 * p) 192]
  have hT : addT.Ok L S' C d0 rs := by
    refine ⟨fun q hq ↦ ?_, rfl, ?_, fun i a n h ↦ ?_, by decide⟩
    · simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact G.ro.sub (by decide) (by omega)
      · exact ⟨by decide, by decide, show 192 * p + 192 ≤ 307200 by omega⟩
    · simp [rs, Rk.Off]
    · rcases i with _ | _ | i <;> simp [rs, addT] at h ⊢
  have hw : Ev (addT.env L rs s0.data 0) (.load 1 0 2) p := (env_load (x := .fx (oa + BitVec.ofNat 64 (3200 * dg + 2 * i)) 2) rfl).trans (by
    show BitVec.ofNat 64 (wordOf _ (oa + BitVec.ofNat 64 (3200 * dg + 2 * i) + 0#64) 2) = _
    rw [BitVec.add_zero, G.ro.wo h.live (by omega), G.o dg hd i (by omega)])
  have hz := hw.zx16 (by omega)
  refine addT.go hg B.cs B.code h.live hT (by decide) h.rsp (fun _ h ↦ (nomatch h)) (fun q hq ↦ ?_) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wAdd (fun lf hlf ↦ ?_) h.pc
    fun lf hlf s1 hL ↦ ?_
  · simp only [addT, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [env_base (x := .fx (oa + BitVec.ofNat 64 (3200 * dg + 2 * i)) 2) rfl]
      refine (Ev.ptr (env := addT.env L rs s0.data 0) (a := .reg .rbx) (b := .reg .rdi) dr.rbx rdi).trans ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (BitVec.add_zero _).symm
    · rw [env_base (x := .pl 1 (192 * p) 192) rfl]
      refine (Ev.ptr (env := addT.env L rs s0.data 0) (a := .reg .r13) (p := L.pl) dr.r13 ((hz.add (hz.mul 2)).shl32 (m := 6) (by decide) (by omega))).trans ?_
      rw [show (p + p * 2) * 2 ^ 6 = 192 * p by omega]
      exact (BitVec.add_zero _).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := add_regs
  have hq := eval_not (Ev.eq (env := addT.env L rs s0.data 0) (a := .reg .rsi) (b := .bin .add .W64 (.lit 2) (.reg .rdi)) (n := 2 * e) (m := 2 + 2 * i) rsi
    ((Ev.lit 2).add (Ev.reg rdi)) (by omega) (by omega))
  have key : lf.S = wAdd.S0 → lf.stop = .at (if i + 1 = e then 574 else 616) → Eventually C.tr P s1 := fun hS hst ↦ by
    rw [← hS] at g1 g2 g3 g4 g5 g6 g7
    have hc : Chg L S' [] s0.data.dmem s1.data.dmem := hL.same g3
    refine cont s1 (hL.at' hst g1 h.df h.live hc limNil_ok) (hL.kr g1) ((hL.reg g2).trans (((Ev.lit 2).add (Ev.reg rdi)).trans (by rw [show 2 + 2 * i = 2 * (i + 1) by omega]))) hc
      (fun w hw ↦ ?_) fun w hw ↦ ?_
    · rw [hL.vat g4 rfl hw, g6 w hw]
      exact ha w hw
    · rw [hL.vat g5 rfl hw, g7 w hw]
      show ext .W64 (low .W64 _ ^^^ low .W64 _) = _
      rw [low_W64, low_W64, ext_W64, env_w (r := 2) (i := 1) (o := 192 * p) (n := 192) rfl, hP p hp w hw, show (vS vB w).eval (addT.env L rs s0.data 0) = _ from hb w hw,
        ← BitVec.ofNat_xor]
      rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have h5 := cond1 hL.conds
    rw [hq] at h5
    exact key rfl (by rw [ite_eq_right (by simp at h5; omega)])
  · have h5 := cond1 hL.conds
    rw [hq] at h5
    exact key rfl (by rw [ite_eq_left (by simp at h5; omega)])

/-- The payloads from place `i` of the order on (`616 → 574`). -/
theorem add_loop (B : Body L S' C k d0) (G : Grp L S' C d0 oa sa ord st) {dg : Nat} (hd : dg < 24) {Pl : ℕ → Part} {i e : Nat} (he : e ≤ 1600)
    {s0 : MachineState} (dr : DigR L oa sa rb dg s0.data) (rsi : reg s0.data .rsi = BitVec.ofNat 64 (2 * e)) (hP : PayAt L Pl s0.data.dmem) {a : Part} {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 574 s1 → Kr [.rdi, .r9] s0.data s1.data → Chg L S' [] s0.data.dmem s1.data.dmem → VAt vA s1.data a →
      VAt vB s1.data ((List.range (e - i)).foldl (fun acc u ↦ partAdd acc (Pl (ord dg (i + u)))) partZero) → Eventually C.tr P s1) :
    ∀ u, i + u < e → ∀ s, At L S' k d0 616 s → Kr [.rdi, .r9] s0.data s.data → reg s.data .rdi = BitVec.ofNat 64 (2 * (i + u)) → Chg L S' [] s0.data.dmem s.data.dmem →
      VAt vA s.data a → VAt vB s.data ((List.range u).foldl (fun acc u ↦ partAdd acc (Pl (ord dg (i + u)))) partZero) → Eventually C.tr P s := by
  intro u hu s h kr rdi hc ha hb
  refine add_step B G hd (b := (List.range u).foldl (fun acc u ↦ partAdd acc (Pl (ord dg (i + u)))) partZero) hu he h (dr.keep kr rfl) rdi
    ((kr .rsi (by decide) rfl).trans rsi) (hP.keep B.geo hc fun _ h ↦ (nomatch h)) ha hb fun s1 h1 k1 r1 c1 a1 b1 ↦ ?_
  have kr1 : Kr [.rdi, .r9] s0.data s1.data := fun g x y ↦ (k1 g x y).trans (kr g x y)
  have b1' : VAt vB s1.data ((List.range (u + 1)).foldl (fun acc u ↦ partAdd acc (Pl (ord dg (i + u)))) partZero) := by
    rw [List.range_succ, List.foldl_append]; exact b1
  by_cases hl : i + u + 1 = e
  · rw [ite_eq_left hl] at h1
    exact cont s1 h1 kr1 (hc.join c1) a1 (by rwa [show e - i = u + 1 by omega])
  · rw [ite_eq_right hl] at h1
    exact add_loop B G hd he dr rsi hP cont (u + 1) (by omega) s1 h1 kr1 r1 (hc.join c1) a1 b1'
termination_by u => e - (i + u)

/-- **A bucket's sum** (`597 → 574`): the payloads of digit value `16 h + l`. -/
theorem bkt_step (B : Body L S' C k d0) (G : Grp L S' C d0 oa sa ord st) {dg : Nat} (hd : dg < 24) {Pl : ℕ → Part} {h l : Nat} (hh : h < 16) (hl : l < 16)
    {s0 : MachineState} (h0 : At L S' k d0 597 s0) (dr : DigR L oa sa rb dg s0.data) (rcx : reg s0.data .rcx = sa + BitVec.ofNat 64 (514 * dg + 32 * h))
    (rdx : reg s0.data .rdx = BitVec.ofNat 64 l) (hP : PayAt L Pl s0.data.dmem) {a : Part} (ha : VAt vA s0.data a) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 574 s1 → Kr [.rsi, .rdi, .r9] s0.data s1.data → Chg L S' [] s0.data.dmem s1.data.dmem → VAt vA s1.data a →
      VAt vB s1.data (bucketW Pl (ord dg) (st dg) (16 * h + l)) → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  have hg := B.geo
  set v := 16 * h + l with hv
  have hm := (G.ok dg hd).1 v (by omega)
  have hle := G.st_le hd (256 - (v + 1)) (v + 1) (by omega)
  let rs : List Rk := [.fx (sa + BitVec.ofNat 64 (514 * dg + 2 * v)) 4]
  have hT : bktT.Ok L S' C d0 rs := by
    refine ⟨fun q hq ↦ ?_, rfl, ?_, fun i a n h ↦ ?_, by decide⟩
    · obtain rfl := List.mem_singleton.1 hq
      exact G.rs.sub (by decide) (by omega)
    · simp [rs, Rk.Off]
    · rcases i with _ | i <;> simp [rs, bktT] at h ⊢
  have w0 : Ev (bktT.env L rs s0.data 0) (.load 1 0 2) (st dg v) := (env_load (x := .fx (sa + BitVec.ofNat 64 (514 * dg + 2 * v)) 4) rfl).trans (by
    show BitVec.ofNat 64 (wordOf _ (sa + BitVec.ofNat 64 (514 * dg + 2 * v) + 0#64) 2) = _
    rw [BitVec.add_zero, G.rs.wo h0.live (by omega), G.s dg hd v (by omega)])
  have w1 : Ev (bktT.env L rs s0.data 0) (.load 1 2 2) (st dg (v + 1)) := (env_load (x := .fx (sa + BitVec.ofNat 64 (514 * dg + 2 * v)) 4) rfl).trans (by
    show BitVec.ofNat 64 (wordOf _ (sa + BitVec.ofNat 64 (514 * dg + 2 * v) + BitVec.ofNat 64 2) 2) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 514 * dg + 2 * v + 2 = 514 * dg + 2 * (v + 1) by omega, G.rs.wo h0.live (by omega), G.s dg hd (v + 1) (by omega)])
  have z0 : Ev (bktT.env L rs s0.data 0) (z16 (.load 1 0 2)) (st dg v) := w0.zx16 (by omega)
  have z1 : Ev (bktT.env L rs s0.data 0) (z16 (z16 (.load 1 2 2))) (st dg (v + 1)) := (w1.zx16 (by omega)).zx16 (by omega)
  have q1 := z1.ultW (w := .W16) z0 (show _ < 2 ^ 16 by omega) (show _ < 2 ^ 16 by omega)
  have q2 := eval_not (z1.ultW (w := .W32) (.lit 1601) (show _ < 2 ^ 32 by omega) (by decide))
  have q3 := z0.eqW (w := .W16) z1 (show _ < 2 ^ 16 by omega) (show _ < 2 ^ 16 by omega)
  refine bktT.go hg B.cs B.code h0.live hT (by decide) h0.rsp (fun _ h ↦ (nomatch h)) (fun q hq ↦ ?_) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wBkt (fun lf hlf ↦ ?_) h0.pc
    fun lf hlf s1 hL ↦ ?_
  · obtain rfl := List.mem_singleton.1 hq
    rw [env_base (x := .fx (sa + BitVec.ofNat 64 (514 * dg + 2 * v)) 4) rfl]
    refine (Ev.ptr (env := bktT.env L rs s0.data 0) (a := .reg .rcx) rcx ((Ev.reg (r := .rdx) rdx).mul 2)).trans ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 514 * dg + 32 * h + l * 2 = 514 * dg + 2 * v by omega]
    exact (BitVec.add_zero _).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl <;> trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl
  · have := q1.symm.trans (cond1 hL.conds)
    simp at this; omega
  · have := q2.symm.trans (cond1 hL.conds)
    simp at this; omega
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := bkt_regs _ (by simp : wBkt.S2 ∈ [wBkt.S2, wBkt.S3])
    have := q3.symm.trans (cond1 hL.conds)
    have heq : st dg v = st dg (v + 1) := by simpa using this
    have hc : Chg L S' [] s0.data.dmem s1.data.dmem := hL.same g2
    have kr := hL.kr g1
    refine cont s1 (hL.at' rfl g1 h0.df h0.live hc limNil_ok) (fun g x y ↦ kr g x (by simp at y ⊢; exact ⟨y.1, y.2.1⟩)) hc (fun w hw ↦ ?_) fun w hw ↦ ?_
    · rw [hL.vat g3 rfl hw, g5 w hw]; exact ha w hw
    · rw [hL.vat g4 rfl hw, g6 w hw, bucketW, ← heq, Nat.sub_self]
      rfl
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := bkt_regs _ (by simp : wBkt.S3 ∈ [wBkt.S2, wBkt.S3])
    have := q3.symm.trans (cond1 hL.conds)
    have hne : st dg v ≠ st dg (v + 1) := by simpa using this
    have hc : Chg L S' [] s0.data.dmem s1.data.dmem := hL.same g2
    have kr := hL.kr g1
    have kr' : Kr [.rsi, .rdi, .r9] s0.data s1.data := fun g x y ↦ kr g x (by simp at y ⊢; exact ⟨y.1, y.2.1⟩)
    have rsi1 : reg s1.data .rsi = BitVec.ofNat 64 (2 * st dg (v + 1)) := (hL.reg bkt_reg3.1).trans ((z1.add32 z1 (by omega)).trans (by rw [← Nat.two_mul]))
    have rdi1 : reg s1.data .rdi = BitVec.ofNat 64 (2 * (st dg v + 0)) := (hL.reg bkt_reg3.2).trans ((z0.add32 z0 (by omega)).trans (by rw [← Nat.two_mul]; rfl))
    have a1 : VAt vA s1.data a := fun w hw ↦ by rw [hL.vat g3 rfl hw, g5 w hw]; exact ha w hw
    have b1 : VAt vB s1.data ((List.range 0).foldl (fun acc u ↦ partAdd acc (Pl (ord dg (st dg v + u)))) partZero) := fun w hw ↦ by rw [hL.vat g4 rfl hw, g6 w hw]; rfl
    refine add_loop B G hd hle (dr.keep kr' rfl) rsi1 (hP.keep hg hc fun _ h ↦ (nomatch h)) (fun s2 h2 k2 c2 a2 b2 ↦ ?_) 0 (by omega) s1
      (hL.at' rfl g1 h0.df h0.live hc limNil_ok) (fun _ _ _ ↦ rfl) rdi1 (fun _ _ _ ↦ rfl) a1 b1
    exact cont s2 h2 (fun g x y ↦ (k2 g x (by simp at y ⊢; exact ⟨y.2.1, y.2.2⟩)).trans (kr' g x y)) (hc.join c2) a2 b2

/-! ## The nibbles -/

/-- **A bucket added to its nibbles' sums** (`574 → 597`, `548`). -/
theorem sum_step (B : Body L S' C k d0) {l : Nat} (hl : l < 16) {s0 : MachineState} (h0 : At L S' k d0 574 s0) (rdx : reg s0.data .rdx = BitVec.ofNat 64 l)
    (r8 : reg s0.data .r8 = BitVec.ofNat 64 (192 * l)) {lo : ℕ → Part} (hlo : LowAt L lo s0.data.dmem) {a b : Part} (ha : VAt vA s0.data a) (hb : VAt vB s0.data b)
    {P : MachineState → Prop} (cont : ∀ s1, At L S' k d0 (if l = 15 then 548 else 597) s1 → Kr [.rdx, .r8] s0.data s1.data → reg s1.data .rdx = BitVec.ofNat 64 (l + 1) →
      reg s1.data .r8 = BitVec.ofNat 64 (192 * (l + 1)) → Chg L S' [(0, 1280, 4352)] s0.data.dmem s1.data.dmem → LowAt L (Function.update lo l (partAdd (lo l) b)) s1.data.dmem →
      VAt vA s1.data (partAdd a b) → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  have hg := B.geo
  let rs : List Rk := [.pl 0 (1280 + 192 * l) 192]
  have hT : sumT.Ok L S' C d0 rs := by
    refine ⟨fun q hq ↦ ?_, rfl, ?_, fun i a n h ↦ ?_, by decide⟩
    · obtain rfl := List.mem_singleton.1 hq
      exact ⟨by decide, by decide, show 1280 + 192 * l + 192 ≤ 10752 by omega⟩
    · simp [rs, Rk.Off, sumT]; omega
    · rcases i with _ | i <;> simp [rs] at h ⊢
  have e0 : (sumT.env L rs s0.data 0).base 0 = L.F := by rw [env_base (x := .pl 0 0 32) rfl]; exact BitVec.add_zero _
  refine sumT.go hg B.cs B.code h0.live hT (by decide) h0.rsp (fun _ h ↦ (nomatch h)) (fun q hq ↦ ?_) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wSum (fun lf hlf ↦ ?_) h0.pc
    fun lf hlf s1 hL ↦ ?_
  · obtain rfl := List.mem_singleton.1 hq
    rw [env_base (x := .pl 0 (1280 + 192 * l) 192) rfl]
    refine (Ev.ptr (env := sumT.env L rs s0.data 0) (a := .ptr 0 0) (b := .reg .r8) (p := L.F) (by show (sumT.env L rs s0.data 0).base 0 + 0#64 = _; rw [e0, BitVec.add_zero]) r8).trans ?_
    have := off_back L.F (192 * l) 1280
    rw [Nat.add_comm (192 * l)] at this
    exact this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := sum_regs
  have hq := Ev.eq (env := sumT.env L rs s0.data 0) (a := .bin .add .W64 (.lit 192) (.reg .r8)) (n := 192 + 192 * l) (m := 3072) ((Ev.lit 192).add (Ev.reg r8)) (.lit 3072) (by omega) (by decide)
  have key : lf.S = wSum.S0 → lf.stop = .at (if l = 15 then 548 else 597) → Eventually C.tr P s1 := fun hS hst ↦ by
    rw [← hS] at g1 g2 g3 g4 g5 g6 g7
    have hc' : Chg L S' [(0, 1280 + 192 * l, 1280 + 192 * l + 192)] s0.data.dmem s1.data.dmem := hL.chg g4 fun p hp ↦ by
      obtain rfl := List.mem_singleton.1 hp
      exact ⟨0, 1280 + 192 * l, 192, rfl, _, List.mem_singleton_self _, rfl, Nat.le_refl _, Nat.le_refl _⟩
    have hc : Chg L S' [(0, 1280, 4352)] s0.data.dmem s1.data.dmem := hc'.mono fun p hp ↦ by
      obtain rfl := List.mem_singleton.1 hp
      exact ⟨_, List.mem_singleton_self _, rfl, show 1280 ≤ 1280 + 192 * l by omega, show 1280 + 192 * l + 192 ≤ 4352 by omega⟩
    refine cont s1 (hL.at' hst g1 h0.df h0.live hc fun p hp ↦ by obtain rfl := List.mem_singleton.1 hp; exact ⟨by decide, by decide⟩) (hL.kr g1)
      ((hL.reg g2).trans (Ev.add (Ev.reg (r := .rdx) rdx) (.lit 1))) ((hL.reg g3).trans (((Ev.lit 192).add (Ev.reg (r := .r8) r8)).trans (by rw [show 192 + 192 * l = 192 * (l + 1) by omega])))
      hc (fun j hj w hw ↦ ?_) fun w hw ↦ ?_
    · by_cases hjl : j = l
      · subst hjl
        rw [Function.update_self, hL.w (r := 1) (i := 0) (o := 1280 + 192 * j) (n := 192) rfl (by omega), g7 w hw]
        show ext .W64 (low .W64 _ ^^^ low .W64 _) = _
        rw [low_W64, low_W64, ext_W64, env_w (r := 1) (i := 0) (o := 1280 + 192 * j) (n := 192) rfl, hlo j hj w hw, show (vS vB w).eval (sumT.env L rs s0.data 0) = _ from hb w hw,
          ← BitVec.ofNat_xor, Nat.xor_comm]
        rfl
      · rw [Function.update_of_ne hjl, ← hlo j hj w hw]
        refine hg.w hc' (by decide) (show 1280 + 192 * j + 8 * w + 8 ≤ 10752 by omega) fun p hp ↦ ?_
        obtain rfl := List.mem_singleton.1 hp
        refine ⟨show 0 < 4 by decide, show 1280 + 192 * l + 192 ≤ 10752 by omega, fun _ ↦ ?_⟩
        dsimp only
        omega
    · rw [hL.vat g5 rfl hw, g6 w hw]
      show ext .W64 (low .W64 _ ^^^ low .W64 _) = _
      rw [low_W64, low_W64, ext_W64, show (vS vB w).eval (sumT.env L rs s0.data 0) = _ from hb w hw, show (vS vA w).eval (sumT.env L rs s0.data 0) = _ from ha w hw,
        ← BitVec.ofNat_xor, Nat.xor_comm]
      rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have h5 := cond1 hL.conds
    rw [hq] at h5
    exact key rfl (by rw [ite_eq_left (by simp at h5; omega)])
  · have h5 := cond1 hL.conds
    rw [hq] at h5
    exact key rfl (by rw [ite_eq_right (by simp at h5; omega)])

omit [Host] in
theorem limLow_ok : LimOk [(0, 1280, 4352)] := fun p hp ↦ by obtain rfl := List.mem_singleton.1 hp; exact ⟨by decide, by decide⟩

/-- **The sixteen low nibbles of `h`** (`597 → 548`). -/
theorem lo_loop (B : Body L S' C k d0) (G : Grp L S' C d0 oa sa ord st) {dg : Nat} (hd : dg < 24) {Pl : ℕ → Part} {h : Nat} (hh : h < 16)
    {s0 : MachineState} (dr : DigR L oa sa rb dg s0.data) (rcx : reg s0.data .rcx = sa + BitVec.ofNat 64 (514 * dg + 32 * h)) (hP : PayAt L Pl s0.data.dmem)
    {lo : ℕ → Part} {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 548 s1 → Kr [.rsi, .rdi, .r9, .rdx, .r8] s0.data s1.data → Chg L S' [(0, 1280, 4352)] s0.data.dmem s1.data.dmem →
      LowAt L ((List.range 16).foldl (lowStep Pl (ord dg) (st dg) h) (lo, partZero)).1 s1.data.dmem →
      VAt vA s1.data ((List.range 16).foldl (lowStep Pl (ord dg) (st dg) h) (lo, partZero)).2 → Eventually C.tr P s1) :
    ∀ l, l < 16 → ∀ s, At L S' k d0 597 s → Kr [.rsi, .rdi, .r9, .rdx, .r8] s0.data s.data → Chg L S' [(0, 1280, 4352)] s0.data.dmem s.data.dmem →
      reg s.data .rdx = BitVec.ofNat 64 l → reg s.data .r8 = BitVec.ofNat 64 (192 * l) → LowAt L ((List.range l).foldl (lowStep Pl (ord dg) (st dg) h) (lo, partZero)).1 s.data.dmem →
      VAt vA s.data ((List.range l).foldl (lowStep Pl (ord dg) (st dg) h) (lo, partZero)).2 → Eventually C.tr P s := by
  intro l hl s h1 kr hc rdx r8 hlo ha
  have hg := B.geo
  have hP1 : PayAt L Pl s.data.dmem := hP.keep hg hc fun p hp ↦ by obtain rfl := List.mem_singleton.1 hp; exact ⟨by decide, by decide, by decide⟩
  refine bkt_step B G hd hh hl h1 (dr.keep kr rfl) ((kr .rcx (by decide) rfl).trans rcx) rdx hP1 ha fun s2 h2 k2 c2 a2 b2 ↦ ?_
  have hlo2 := fun j (hj : j < 16) w (hw : w < 24) ↦ (hg.w c2 (i := 0) (o := 1280 + 192 * j + 8 * w) (by decide) (show 1280 + 192 * j + 8 * w + 8 ≤ 10752 by omega)
    fun _ h ↦ (nomatch h)).trans (hlo j hj w hw)
  refine sum_step B hl h2 ((k2 .rdx (by decide) rfl).trans rdx) ((k2 .r8 (by decide) rfl).trans r8) hlo2 a2 b2 fun s3 h3 k3 d3 e3 c3 lo3 a3 ↦ ?_
  have kr3 : Kr [.rsi, .rdi, .r9, .rdx, .r8] s0.data s3.data := fun g x y ↦ by
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff] at y
    obtain ⟨y1, y2, y3, y4, y5⟩ := y
    exact (k3 g x (by simp [y4, y5])).trans ((k2 g x (by simp [y1, y2, y3])).trans (kr g x (by simp [y1, y2, y3, y4, y5])))
  have hc3 : Chg L S' [(0, 1280, 4352)] s0.data.dmem s3.data.dmem := (hc.join c2.nil).join c3
  have lo3' : LowAt L ((List.range (l + 1)).foldl (lowStep Pl (ord dg) (st dg) h) (lo, partZero)).1 s3.data.dmem := by
    rw [List.range_succ, List.foldl_append]; exact lo3
  have a3' : VAt vA s3.data ((List.range (l + 1)).foldl (lowStep Pl (ord dg) (st dg) h) (lo, partZero)).2 := by
    rw [List.range_succ, List.foldl_append]; exact a3
  by_cases hl15 : l = 15
  · subst hl15
    exact cont s3 h3 kr3 hc3 lo3' a3'
  · rw [ite_eq_right hl15] at h3
    exact lo_loop B G hd hh dr rcx hP cont (l + 1) (by omega) s3 h3 kr3 hc3 d3 e3 lo3' a3'
termination_by l => 16 - l

omit [Host] in
theorem limHi_ok : LimOk [(0, 7648, 10720)] := fun p hp ↦ by obtain rfl := List.mem_singleton.1 hp; exact ⟨by decide, by decide⟩

/-- **A high nibble's sum stored** (`548 → 597`, `630`). -/
theorem hi_step (B : Body L S' C k d0) {h : Nat} (hh : h < 16) {s0 : MachineState} (h0 : At L S' k d0 548 s0) (rax : reg s0.data .rax = BitVec.ofNat 64 h)
    {sd : BitVec 64} (r15 : reg s0.data .r15 = sd) {hi : ℕ → Part} (hhi : HiAt L hi h s0.data.dmem) {a : Part} (ha : VAt vA s0.data a) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 (if h = 15 then 630 else 597) s1 → Kr [.rax, .rcx, .rdx, .r8] s0.data s1.data →
      (h ≠ 15 → reg s1.data .rax = BitVec.ofNat 64 (h + 1) ∧ reg s1.data .rcx = sd + BitVec.ofNat 64 (32 * (h + 1)) ∧ reg s1.data .rdx = BitVec.ofNat 64 0 ∧
        reg s1.data .r8 = BitVec.ofNat 64 0 ∧ VAt vA s1.data partZero) →
      Chg L S' [(0, 7648, 10720)] s0.data.dmem s1.data.dmem → HiAt L (Function.update hi h a) (h + 1) s1.data.dmem → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  have hg := B.geo
  let rs : List Rk := [.pl 0 (7648 + 192 * h) 192]
  have hT : hiT.Ok L S' C d0 rs := by
    refine ⟨fun q hq ↦ ?_, rfl, ?_, fun i a n h ↦ ?_, by decide⟩
    · obtain rfl := List.mem_singleton.1 hq
      exact ⟨by decide, by decide, show 7648 + 192 * h + 192 ≤ 10752 by omega⟩
    · simp [rs, Rk.Off, hiT]; omega
    · rcases i with _ | i <;> simp [rs] at h ⊢
  have e0 : (hiT.env L rs s0.data 0).base 0 = L.F := by rw [env_base (x := .pl 0 0 32) rfl]; exact BitVec.add_zero _
  have hrax : Ev (hiT.env L rs s0.data 0) (.reg .rax) h := rax
  refine hiT.go hg B.cs B.code h0.live hT (by decide) h0.rsp (fun _ h ↦ (nomatch h)) (fun q hq ↦ ?_) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wHi (fun lf hlf ↦ ?_) h0.pc
    fun lf hlf s1 hL ↦ ?_
  · obtain rfl := List.mem_singleton.1 hq
    rw [env_base (x := .pl 0 (7648 + 192 * h) 192) rfl]
    refine (Ev.ptr (env := hiT.env L rs s0.data 0) (a := .ptr 0 0) (p := L.F) (by show (hiT.env L rs s0.data 0).base 0 + 0#64 = _; rw [e0, BitVec.add_zero])
      ((hrax.add (hrax.mul 2)).shl (m := 6) (by decide))).trans ?_
    have := off_back L.F (192 * h) 7648
    rw [Nat.add_comm (192 * h)] at this
    rw [show (h + h * 2) * 2 ^ 6 = 192 * h by omega]
    exact this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hi_regs
  have hq := Ev.eq (hrax.add (.lit 1)) (.lit 16) (by omega) (by decide)
  have mem : lf.S ∈ [wHi.S0, wHi.S1] → Chg L S' [(0, 7648, 10720)] s0.data.dmem s1.data.dmem ∧ HiAt L (Function.update hi h a) (h + 1) s1.data.dmem := fun hS ↦ by
    obtain ⟨w1, w2⟩ := g0 _ hS
    have hc' : Chg L S' [(0, 7648 + 192 * h, 7648 + 192 * h + 192)] s0.data.dmem s1.data.dmem := hL.chg w1 fun p hp ↦ by
      obtain rfl := List.mem_singleton.1 hp
      exact ⟨0, 7648 + 192 * h, 192, rfl, _, List.mem_singleton_self _, rfl, Nat.le_refl _, Nat.le_refl _⟩
    refine ⟨hc'.mono fun p hp ↦ ?_, fun j hj w hw ↦ ?_⟩
    · obtain rfl := List.mem_singleton.1 hp
      exact ⟨_, List.mem_singleton_self _, rfl, show 7648 ≤ 7648 + 192 * h by omega, show 7648 + 192 * h + 192 ≤ 10720 by omega⟩
    · by_cases hjh : j = h
      · subst hjh
        rw [Function.update_self, hL.w (r := 1) (i := 0) (o := 7648 + 192 * j) (n := 192) rfl (by omega), w2 w hw]
        exact ha w hw
      · rw [Function.update_of_ne hjh, ← hhi j (by omega) w hw]
        refine hg.w hc' (by decide) (show 7648 + 192 * j + 8 * w + 8 ≤ 10752 by omega) fun p hp ↦ ?_
        obtain rfl := List.mem_singleton.1 hp
        refine ⟨show 0 < 4 by decide, show 7648 + 192 * h + 192 ≤ 10752 by omega, fun _ ↦ ?_⟩
        dsimp only
        omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · obtain ⟨hc, hH⟩ := mem (by simp)
    have h15 : h = 15 := by have := hq.symm.trans (cond1 hL.conds); simpa using this
    have kr := hL.kr g1
    exact cont s1 (by rw [ite_eq_left h15]; exact hL.at' rfl g1 h0.df h0.live hc limHi_ok) (fun g x y ↦ kr g x (by simp at y ⊢; exact ⟨y.1, y.2.1⟩)) (fun h ↦ absurd h15 h) hc hH
  · obtain ⟨hc, hH⟩ := mem (by simp)
    have h15 : h ≠ 15 := by have := hq.symm.trans (cond1 hL.conds); simpa using this
    refine cont s1 (by rw [ite_eq_right h15]; exact hL.at' rfl g2 h0.df h0.live hc limHi_ok) (hL.kr g2) (fun _ ↦ ⟨(hL.reg g3).trans (hrax.add (.lit 1)), ?_, hL.reg g5, hL.reg g6,
      fun w hw ↦ by rw [hL.vat g7 rfl hw, g8 w hw]; rfl⟩) hc hH
    refine (hL.reg g4).trans ((Ev.ptr (env := hiT.env L rs s0.data 0) (a := .reg .r15) r15 ((hrax.add (.lit 1)).shl (m := 5) (by decide))).trans ?_)
    rw [show (h + 1) * 2 ^ 5 = 32 * (h + 1) by omega]

/-- What a digit's nibble sums write. -/
abbrev limNib : List (Nat × Nat × Nat) := [(0, 1280, 4352), (0, 7648, 10720)]

/-- **The sixteen high nibbles** (`597 → 630`): `lowHighW`. -/
theorem hi_loop (B : Body L S' C k d0) (G : Grp L S' C d0 oa sa ord st) {dg : Nat} (hd : dg < 24) {Pl : ℕ → Part}
    {s0 : MachineState} (dr : DigR L oa sa rb dg s0.data) (hP : PayAt L Pl s0.data.dmem) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 630 s1 → Kr [.rsi, .rdi, .r9, .rdx, .r8, .rax, .rcx] s0.data s1.data → Chg L S' limNib s0.data.dmem s1.data.dmem →
      LowAt L (lowHighW Pl (ord dg) (st dg)).1 s1.data.dmem → HiAt L (lowHighW Pl (ord dg) (st dg)).2 16 s1.data.dmem → Eventually C.tr P s1) :
    ∀ h, h < 16 → ∀ s, At L S' k d0 597 s → Kr [.rsi, .rdi, .r9, .rdx, .r8, .rax, .rcx] s0.data s.data → Chg L S' limNib s0.data.dmem s.data.dmem →
      reg s.data .rax = BitVec.ofNat 64 h → reg s.data .rcx = sa + BitVec.ofNat 64 (514 * dg + 32 * h) → reg s.data .rdx = BitVec.ofNat 64 0 → reg s.data .r8 = BitVec.ofNat 64 0 →
      VAt vA s.data partZero → LowAt L ((List.range h).foldl (highStep Pl (ord dg) (st dg)) (fun _ ↦ partZero, fun _ ↦ partZero)).1 s.data.dmem →
      HiAt L ((List.range h).foldl (highStep Pl (ord dg) (st dg)) (fun _ ↦ partZero, fun _ ↦ partZero)).2 h s.data.dmem → Eventually C.tr P s := by
  intro h hh s h1 kr hc rax rcx rdx r8 ha hlo hhi
  have hg := B.geo
  have dr1 := dr.keep kr rfl
  have hP1 : PayAt L Pl s.data.dmem := hP.keep hg hc fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  refine lo_loop B G hd hh dr1 rcx hP1 (fun s2 h2 k2 c2 lo2 a2 ↦ ?_) 0 (by decide) s h1 (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) rdx r8 hlo ha
  have hhi2 : HiAt L ((List.range h).foldl (highStep Pl (ord dg) (st dg)) (fun _ ↦ partZero, fun _ ↦ partZero)).2 h s2.data.dmem := fun j hj w hw ↦
    (hg.w c2 (by decide) (show 7648 + 192 * j + 8 * w + 8 ≤ 10752 by omega) fun p hp ↦ by
      obtain rfl := List.mem_singleton.1 hp; exact ⟨by decide, by decide, fun _ ↦ .inl (show 4352 ≤ 7648 + 192 * j + 8 * w by omega)⟩).trans (hhi j hj w hw)
  refine hi_step B hh h2 ((k2 .rax (by decide) rfl).trans rax) ((k2 .r15 (by decide) rfl).trans dr1.r15) hhi2 a2 fun s3 h3 k3 r3 c3 hi3 ↦ ?_
  have kr3 : Kr [.rsi, .rdi, .r9, .rdx, .r8, .rax, .rcx] s0.data s3.data := fun g x y ↦ by
    have y0 := y
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff] at y
    obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := y
    exact (k3 g x (by simp [y4, y5, y6, y7])).trans ((k2 g x (by simp [y1, y2, y3, y4, y5])).trans (kr g x y0))
  have c2' : Chg L S' limNib s.data.dmem s2.data.dmem := c2.mono fun p hp ↦ ⟨p, by rw [List.mem_singleton.1 hp]; exact List.mem_cons_self, rfl, Nat.le_refl _, Nat.le_refl _⟩
  have c3' : Chg L S' limNib s2.data.dmem s3.data.dmem := c3.mono fun p hp ↦ ⟨p, by rw [List.mem_singleton.1 hp]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, Nat.le_refl _, Nat.le_refl _⟩
  have hc3 : Chg L S' limNib s0.data.dmem s3.data.dmem := (hc.join c2').join c3'
  have lo3 : LowAt L ((List.range (h + 1)).foldl (highStep Pl (ord dg) (st dg)) (fun _ ↦ partZero, fun _ ↦ partZero)).1 s3.data.dmem := fun j hj w hw ↦ by
    refine (hg.w c3 (by decide) (show 1280 + 192 * j + 8 * w + 8 ≤ 10752 by omega) fun p hp ↦ by
      obtain rfl := List.mem_singleton.1 hp; exact ⟨by decide, by decide, fun _ ↦ .inr (show 1280 + 192 * j + 8 * w + 8 ≤ 7648 by omega)⟩).trans ?_
    rw [List.range_succ (n := h), List.foldl_append]
    exact lo2 j hj w hw
  have hi3' : HiAt L ((List.range (h + 1)).foldl (highStep Pl (ord dg) (st dg)) (fun _ ↦ partZero, fun _ ↦ partZero)).2 (h + 1) s3.data.dmem := by
    rw [List.range_succ (n := h), List.foldl_append]; exact hi3
  by_cases h15 : h = 15
  · subst h15
    exact cont s3 h3 kr3 hc3 lo3 hi3'
  · rw [ite_eq_right h15] at h3
    obtain ⟨e1, e2, e3, e4, e5⟩ := r3 h15
    refine hi_loop B G hd dr hP cont (h + 1) (by omega) s3 h3 kr3 hc3 e1 (e2.trans ?_) e3 e4 e5 lo3 hi3'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
termination_by h => 16 - h

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
