module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PathFwd.Kit
public import ProverAsm.Runtime.X64.Topology.PathFwd.Contract
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# Two path iterators in a frame

`_starts_with` and `_strip_prefix` keep a `Components` for each of their paths, and what `next` returned, in their
frames. Offsets are from the frame's base `fr f m0`.

- `Cp`: a `Components` in the frame; `Pos`: how far it is in its path.
- `Item`: what `next` returned, in the frame.
- `call_word`, `call_in`: a callee that writes some ranges of the frame leaves the others.
- `next_call`, `eq_call`: the two calls.
- `root_val`: the root flag that the entry computes.
-/

namespace ProverAsm.Runtime.Topo.PathFwd

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverAsm.Runtime.Topo.PathBack hiding NextPre NextG

@[expose] public section

/-- A word in the frame. -/
abbrev Fw (f : Nat) (m0 m : MachineData) (o n v : Nat) : Prop := WordAt m.dmem (fr f m0 + BitVec.ofNat 64 o) n v

/-- **A `Components` at `o`** of a path of `n` bytes at `p`: `front` at `t`, `back` at `2`, the root flag `h`. -/
structure Cp (f : Nat) (m0 m : MachineData) (o : Nat) (p : BitVec 64) (n t h : Nat) : Prop where
  ptr : Fw f m0 m o 8 p.toNat
  len : Fw f m0 m (o + 8) 8 n
  front : Fw f m0 m (o + 56) 1 t
  back : Fw f m0 m (o + 57) 1 2
  root : Fw f m0 m (o + 58) 1 h

/-- **`s` of the path's `n` bytes at `p` are taken**, `front` at `t`, the root flag `h`. -/
structure Pos (d : DataMem) (p : BitVec 64) (n s t h : Nat) : Prop where
  le : s ≤ n
  front : t = 1 ∨ t = 2
  root : h ≤ 1
  slash : t = 1 → h = 1 → 0 < n - s ∧ bts d (p + BitVec.ofNat 64 s) 0 = 47

/-- **A component at `o`** with the tag `t`: a part of the path, `l` bytes from `j`, for a name. -/
structure Item (f : Nat) (m0 m : MachineData) (o : Nat) (p : BitVec 64) (n t j l : Nat) : Prop where
  ge : 6 ≤ t
  le : t ≤ 9
  tag : Fw f m0 m o 1 t
  ptr : t = 9 → Fw f m0 m (o + 8) 8 (p + BitVec.ofNat 64 j).toNat
  len : t = 9 → Fw f m0 m (o + 16) 8 l
  part : t = 9 → j + l ≤ n

/-- **The two iterators**, of the paths `p` and `q`, at `c` and `c'`: `s` and `s'` bytes taken, and the tag of `p`'s
prefix, `255`. -/
structure Two (f c c' : Nat) (m0 m : MachineData) (p : BitVec 64) (n : Nat) (q : BitVec 64) (n' s t h s' t' h' : Nat) :
    Prop where
  cp : Cp f m0 m c (p + BitVec.ofNat 64 s) (n - s) t h
  cq : Cp f m0 m c' (q + BitVec.ofNat 64 s') (n' - s') t' h'
  pp : Pos m0.dmem p n s t h
  pq : Pos m0.dmem q n' s' t' h'
  tag : Fw f m0 m (c + 16) 1 255

/-- Registers with addresses in the frame. -/
def Rg (f : Nat) (m0 m : MachineData) (l : List (Reg64 × Nat)) : Prop :=
  AllOf (fun q ↦ reg m q.1 = fr f m0 + BitVec.ofNat 64 q.2) l

/-- `Rg` at a leaf. -/
def rgChk (L : SState) (l : List (Reg64 × Nat)) : Bool := l.all fun q ↦ L.reg q.1 == some (.ptr 0 (q.2 : Int))

/-- A leaf leaves the frame's bytes in the ranges `Ws`. -/
def keepsChk (L : SState) (Ws : List (Nat × Nat)) : Bool := Ws.all fun w ↦ decide (firstOverlap 0 w.1 w.2 L.mem = none)

/-- What a `Components` at `c` uses of its 59 bytes. -/
def cpWs (c : Nat) : List (Nat × Nat) := [(c, 8), (c + 8, 8), (c + 56, 1), (c + 57, 1), (c + 58, 1)]

/-- A leaf copies the `n` bytes at `src` of the frame to `o`. -/
def copyChk (L : SState) (o src n : Nat) : Bool :=
  (List.range n).all fun i ↦ match findWrite 0 (o + i) L.mem with
    | some (.load r k w, t) => decide (r = 0 ∧ t < w ∧ w ≤ 8 ∧ k + t = src + i)
    | _ => false

/-- A leaf that calls `next` again on the path at `c`: it is written back, `front` and `back` at `2`, the root flag `h`,
no prefix. -/
def againChk (L : SState) (c h : Nat) : Bool :=
  copyChk L c c 8 && copyChk L (c + 8) (c + 8) 8 && decide (findWrite 0 (c + 56) L.mem = some (.lit 2, 0)) &&
    decide (findWrite 0 (c + 57) L.mem = some (.lit 2, 0)) && decide (findWrite 0 (c + 58) L.mem = some (.lit h, 0)) &&
    decide (findWrite 0 (c + 16) L.mem = some (.lit 255, 0))

/-- The bytes `Q` are in the ranges `Ws` (offset, size) of the frame. -/
def Within (f : Nat) (m0 : MachineData) (Ws : List (Nat × Nat)) (Q : BitVec 64 → Prop) : Prop :=
  ∀ p, Q p → ∃ w ∈ Ws, ∃ i < w.2, p = fr f m0 + BitVec.ofNat 64 (w.1 + i)

end

public section

section
variable {S S' f lo : Nat} {G' : BitVec 64 → Prop} {rs : List (Nat × Reg64)} {kp : List Reg64}
  {m0 m m1 m2 : MachineData} {p : BitVec 64} {n o v : Nat} {Ws : List (Nat × Nat)}

/-! ## The frame's words -/

/-- **A word of the frame that a callee leaves.** -/
theorem call_word (F : Fn S f lo NoG rs m0) (hr : rspOf m1 = fr f m0) (hS : f + S' ≤ S) (e : MemEff S' G' m1 m2)
    (hG : Within f m0 Ws G') (hW : ∀ w ∈ Ws, w.1 + w.2 ≤ f) (ho : o + n ≤ f)
    (hd : ∀ w ∈ Ws, o + n ≤ w.1 ∨ w.1 + w.2 ≤ o) (hw : Fw f m0 m1 o n v) : Fw f m0 m2 o n v :=
  hw.of_agree fun i hi ↦ by
    have h1 := F.stk.1
    have h3 := F.at_ (o := o + i) (by omega)
    rw [addr_add]
    refine e.same _ fun hs ↦ ?_
    rcases hs with hs | hs
    · have hr1 : (rspOf m1).toNat = (rspOf m0).toNat - f := by rw [hr, F.fr_toNat]
      rw [scratch_iff (by omega)] at hs
      omega
    · obtain ⟨w, hw', j, hj, he⟩ := hG _ hs
      have h4 := hW w hw'
      have h5 := hd w hw'
      have h6 := F.at_ (o := w.1 + j) (by omega)
      rw [← he] at h6
      omega

/-- The body's state after a callee that writes ranges of the frame's locals. -/
theorem call_in (F : Fn S f lo NoG rs m0) (h : In S f NoG rs kp m0 m1) (hr : rspOf m1 = fr f m0) (hS : f + S' ≤ S)
    (e : MemEff S' G' m1 m2) (hG : Within f m0 Ws G') (hW : ∀ w ∈ Ws, w.1 + w.2 ≤ lo)
    (hkp : ∀ r ∈ kp, calleeSaved r = true) : In S f NoG rs kp m0 m2 :=
  h.call F hr hS e (fun p hp ↦ .inl (by
    obtain ⟨w, hw, j, hj, rfl⟩ := hG p hp
    have h1 := hW w hw
    have h2 := F.lo_le
    have h3 := F.le
    have h4 := F.at_ (o := w.1 + j) (by omega)
    unfold Low
    omega)) hkp

/-- A part of the caller's bytes, or none. -/
theorem off_part (h : Off S m p n) {k : Nat} (hk : o + k ≤ n) : Off S m (p + BitVec.ofNat 64 o) k := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · refine ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _), ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    unfold NoWrap
    omega
  · exact h.part hk h0

/-- A byte of the caller's path, in the body. -/
theorem path_kept (F : Fn S f lo NoG rs m0) (h : In S f NoG rs kp m0 m) (ho : Off S m0 p n) {i : Nat} (hi : i < n) :
    bts m.dmem p i = bts m0.dmem p i := by
  unfold bts bt
  rw [h.get F ho hi id]

/-- `PathOrd` of a part of the path, in the body or at the entry. -/
theorem ord_kept (F : Fn S f lo NoG rs m0) (h : In S f NoG rs kp m0 m) (ho : Off S m0 p n) {j l : Nat}
    (hl : j + l ≤ n) : PathOrd m.dmem (p + BitVec.ofNat 64 j) l ↔ PathOrd m0.dmem (p + BitVec.ofNat 64 j) l := by
  have he : ∀ i < l, bts m.dmem (p + BitVec.ofNat 64 j) i = bts m0.dmem (p + BitVec.ofNat 64 j) i := fun i hi ↦ by
    rw [bts_add, bts_add]
    exact path_kept F h ho (by omega)
  exact ⟨fun h' ↦ ord_congr h' fun i hi ↦ (he i hi).symm, fun h' ↦ ord_congr h' he⟩

end

/-! ## The calls -/

section
variable [Host] {S S' f lo : Nat} {rs : List (Nat × Reg64)} {kp : List Reg64} {m0 : MachineData} {st : MachineState}
  {p : BitVec 64} {n s t h a c : Nat}

omit [Host] in
/-- What `next` writes, in the frame. -/
theorem next_within {m1 : MachineData} (hdi : reg m1 .rdi = fr f m0 + BitVec.ofNat 64 a)
    (hsi : reg m1 .rsi = fr f m0 + BitVec.ofNat 64 c) : Within f m0 [(a, 24), (c, 16), (c + 56, 1)] (NextG m1) := by
  intro q hq
  rcases hq with hq | hq | hq <;> obtain ⟨i, hi, he⟩ := inRange_off hq
  · exact ⟨(a, 24), by simp, i, hi, by rw [he, hdi, addr_add]⟩
  · exact ⟨(c, 16), by simp, i, hi, by rw [he, hsi, addr_add]⟩
  · refine ⟨(c + 56, 1), by simp, i, hi, ?_⟩
    rw [he, hsi]
    exact (congrArg (· + _) (addr_add _ c 56)).trans (addr_add _ _ _)

/-- **A call of `next`** on the `Components` at `c`, its result at `a`. It returns to the state's return address with
the frame's other words kept; and either nothing is left, or a component and a shorter path. -/
theorem next_call (hN : NextSpec S') (F : Fn S f lo NoG rs m0) (hI : In S f NoG rs kp m0 st.data)
    (hkp : ∀ r ∈ kp, calleeSaved r = true) (h32 : 32 ≤ S') (hS : f + S' ≤ S) (hsp : rspOf st.data = fr f m0)
    (hdi : reg st.data .rdi = fr f m0 + BitVec.ofNat 64 a) (hsi : reg st.data .rsi = fr f m0 + BitVec.ofNat 64 c)
    (ha : 8 ≤ a ∧ a + 24 ≤ lo) (hc : 8 ≤ c ∧ c + 59 ≤ lo) (hac : a + 24 ≤ c ∨ c + 59 ≤ a) (ho : Off S m0 p n)
    (hC : Cp f m0 st.data c (p + BitVec.ofNat 64 s) (n - s) t h) (hP : Pos m0.dmem p n s t h)
    (hpc : st.pc = Kraken.label! nextLabel) {R : MachineState → Prop} (stop : ∀ st', TopoStop st' → R st')
    (cont : ∀ st', st'.pc = retOf st.data → rspOf st'.data = fr f m0 + BitVec.ofNat 64 8 →
      In S f NoG rs kp m0 st'.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      (∀ o n v, o + n ≤ f → (∀ w ∈ [(a, 24), (c, 16), (c + 56, 1)], o + n ≤ w.1 ∨ w.1 + w.2 ≤ o) →
        Fw f m0 st.data o n v → Fw f m0 st'.data o n v) →
      ((Fw f m0 st'.data a 1 255 ∧ ¬ PathOrd m0.dmem (p + BitVec.ofNat 64 s) (n - s)) ∨
        ∃ s' u j l, s < s' ∧ Cp f m0 st'.data c (p + BitVec.ofNat 64 s') (n - s') 2 h ∧ Pos m0.dmem p n s' 2 h ∧
          Item f m0 st'.data a p n u j l ∧
          (PathOrd m0.dmem (p + BitVec.ofNat 64 s) (n - s) → PathOrd m0.dmem (p + BitVec.ofNat 64 s') (n - s') ∨
            (u = 9 ∧ PathOrd m0.dmem (p + BitVec.ofNat 64 j) l))) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h1 := F.stk.1
  have h2 := F.stk.2.1
  have h3 := F.lo_le
  have h4 := F.le
  have hsn := hP.le
  have e8 : ∀ {x : Nat}, reg st.data .rdi + BitVec.ofNat 64 x = fr f m0 + BitVec.ofNat 64 (a + x) := fun {x} ↦ by
    rw [hdi, addr_add]
  have e9 : ∀ {x : Nat}, reg st.data .rsi + BitVec.ofNat 64 x = fr f m0 + BitVec.ofNat 64 (c + x) := fun {x} ↦ by
    rw [hsi, addr_add]
  have oP : Off S m0 (p + BitVec.ofNat 64 s) (n - s) := off_part ho (by omega)
  have sepF : ∀ {x k : Nat}, x + k ≤ f → ∀ i < n - s,
      ¬ InRange (fr f m0 + BitVec.ofNat 64 x) k (p + BitVec.ofNat 64 s + BitVec.ofNat 64 i) := fun {x k} hx i hi hq ↦ by
    obtain ⟨j, hj, he⟩ := inRange_off hq
    refine oP.2.2 i hi ?_
    rw [he, addr_add, scratchRet_iff h1 h2, F.at_ (by omega)]
    omega
  have pre : NextPre S' (p + BitVec.ofNat 64 s) (n - s) t h st.data :=
    { stk := hI.stack F hsp hS
      le := h32
      df := (by call_rule hI.df)
      out := by rw [hdi]; exact hI.frameOff F hsp hS ha.1 (by decide) (by omega)
      self := by rw [hsi]; exact hI.frameOff F hsp hS hc.1 (by decide) (by omega)
      path := hI.off F hsp hS oP
      sep := by
        rw [hdi, hsi]
        unfold Apart
        rw [F.at_ (by omega), F.at_ (by omega)]
        omega
      sepOut := by rw [hdi]; exact sepF (by omega)
      sepSelf := by rw [hsi]; exact sepF (by omega)
      comps := ⟨by rw [hsi]; exact hC.ptr, by rw [e9]; exact hC.len, by rw [e9]; exact hC.front,
        by rw [e9]; exact hC.root⟩
      back := by rw [e9]; exact hC.back
      front := hP.front
      root := hP.root
      slash := fun ht hh ↦ by
        obtain ⟨h5, h6⟩ := hP.slash ht hh
        exact ⟨h5, (path_kept F hI oP h5).trans h6⟩ }
  obtain ⟨m1, pc⟩ := st
  obtain rfl : pc = _ := hpc
  refine Eventually.bind (hN _ _ _ _ m1 pre) fun st2 hs ↦ ?_
  refine Or.elim hs (fun ⟨hpc2, hsp2, e, hres⟩ ↦ ?_) fun hs ↦ .done _ (stop _ hs)
  have hG := next_within hdi hsi
  have keep : ∀ o n v, o + n ≤ f → (∀ w ∈ [(a, 24), (c, 16), (c + 56, 1)], o + n ≤ w.1 ∨ w.1 + w.2 ≤ o) →
      Fw f m0 m1 o n v → Fw f m0 st2.data o n v := fun o n v ho' hd hw ↦
    call_word F hsp hS e hG (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      omega) ho' hd hw
  have hI2 := call_in F hI hsp hS e hG (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega) hkp
  refine cont st2 hpc2 (hsp2.trans (by rw [hsp])) hI2 e.saved.1 keep ?_
  have o1 : ∀ {j l : Nat}, j + l ≤ n - s →
      (PathOrd m1.dmem (p + BitVec.ofNat 64 s + BitVec.ofNat 64 j) l ↔
        PathOrd m0.dmem (p + BitVec.ofNat 64 (s + j)) l) :=
    fun hl ↦ by rw [ord_kept F hI oP hl, addr_add]
  have o0 : PathOrd m1.dmem (p + BitVec.ofNat 64 s) (n - s) ↔ PathOrd m0.dmem (p + BitVec.ofNat 64 s) (n - s) :=
    ord_kept F hI ho (by omega)
  rcases hres with ⟨h5, h6⟩ | ⟨u, x, g6, g9, htag, hx, hxn, hptr, hlen, hfr, hno, hname⟩
  · exact .inl ⟨by show WordAt _ _ _ _; rw [← hdi]; exact h5, fun h7 ↦ h6 (o0.mpr h7)⟩
  have hC2 : Cp f m0 st2.data c (p + BitVec.ofNat 64 (s + x)) (n - (s + x)) 2 h :=
    { ptr := by show WordAt _ _ _ _; rw [← addr_add p s x, ← hsi]; exact hptr
      len := by show WordAt _ _ _ _; rw [← Nat.sub_sub, ← e9]; exact hlen
      front := by show WordAt _ _ _ _; rw [← e9]; exact hfr
      back := keep _ _ _ (by omega) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega) hC.back
      root := keep _ _ _ (by omega) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega) hC.root }
  have hP2 : Pos m0.dmem p n (s + x) 2 h := ⟨by omega, .inr rfl, hP.root, fun h' ↦ absurd h' (by decide)⟩
  have ox : PathOrd m1.dmem (p + BitVec.ofNat 64 s + BitVec.ofNat 64 x) (n - s - x) ↔
      PathOrd m0.dmem (p + BitVec.ofNat 64 (s + x)) (n - (s + x)) := by
    rw [o1 (by omega), Nat.sub_sub]
  have tag : Fw f m0 st2.data a 1 u := by show WordAt _ _ _ _; rw [← hdi]; exact htag
  by_cases h9 : u = 9
  · obtain ⟨j, l, hjl, h7, h8, hor⟩ := hname h9
    refine .inr ⟨s + x, u, s + j, l, by omega, hC2, hP2, ⟨g6, g9, tag, fun _ ↦ ?_, fun _ ↦ ?_,
      fun _ ↦ by omega⟩, fun h' ↦ ?_⟩
    · show WordAt _ _ _ _
      rw [← e8, ← addr_add p s j]
      exact h7
    · show WordAt _ _ _ _
      rw [← e8]
      exact h8
    · rcases hor (o0.mpr h') with h' | h'
      · exact .inr ⟨h9, (o1 (by omega)).mp h'⟩
      · exact .inl (ox.mp h')
  · exact .inr ⟨s + x, u, 0, 0, by omega, hC2, hP2, ⟨g6, g9, tag, fun h' ↦ absurd h' h9,
      fun h' ↦ absurd h' h9, fun h' ↦ absurd h' h9⟩, fun h' ↦ .inl (ox.mp (hno h9 (o0.mpr h')))⟩

omit [Host] in
/-- A component of the frame, as `eq` reads it. -/
theorem item_at (F : Fn S f lo NoG rs m0) (hI : In S f NoG rs kp m0 st.data) (hS : f + S' ≤ S)
    (hsp : rspOf st.data = fr f m0) (ha : 8 ≤ a ∧ a + 24 ≤ f) (ho : Off S m0 p n) {u j l : Nat}
    (h : Item f m0 st.data a p n u j l) :
    ItemAt S' st.data (fr f m0 + BitVec.ofNat 64 a) u (p + BitVec.ofNat 64 j) l where
  off := hI.frameOff F hsp hS ha.1 (by decide) ha.2
  tag := h.tag
  ge := h.ge
  le := h.le
  ptr := fun h9 ↦ by
    show WordAt _ (_ + BitVec.ofNat 64 8) _ _
    rw [addr_add]
    exact h.ptr h9
  len := fun h9 ↦ by
    show WordAt _ (_ + BitVec.ofNat 64 16) _ _
    rw [addr_add]
    exact h.len h9
  name := fun h9 ↦ hI.off F hsp hS (off_part ho (h.part h9))

/-- **A call of `eq`** on the components at `a` and `c`: AL is `0`, or a name that is more than `/` and `.` in the
second path is one in the first. -/
theorem eq_call (hE : EqSpec S') (F : Fn S f lo NoG rs m0) (hI : In S f NoG rs kp m0 st.data)
    (hkp : ∀ r ∈ kp, calleeSaved r = true) (hS : f + S' ≤ S) (hrule : CallRule m0) (hf16 : f % 16 = 0) (hsp : rspOf st.data = fr f m0)
    (hdi : reg st.data .rdi = fr f m0 + BitVec.ofNat 64 a) (hsi : reg st.data .rsi = fr f m0 + BitVec.ofNat 64 c)
    (ha : 8 ≤ a ∧ a + 24 ≤ f) (hc : 8 ≤ c ∧ c + 24 ≤ f) {q : BitVec 64} {n' u u' j l j' l' : Nat}
    (ho : Off S m0 p n) (ho' : Off S m0 q n') (hslot : Off S m0 (gotAddr "bcmp") 8)
    (hgot : WordAt m0.dmem (gotAddr "bcmp") 8 (Kraken.label! "bcmp").toBitVec.toNat)
    (i1 : Item f m0 st.data a p n u j l) (i2 : Item f m0 st.data c q n' u' j' l')
    (hpc : st.pc = Kraken.label! eqLabel) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = retOf st.data → rspOf st'.data = fr f m0 + BitVec.ofNat 64 8 →
      In S f NoG rs kp m0 st'.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      (∀ o n v, o + n ≤ f → Fw f m0 st.data o n v → Fw f m0 st'.data o n v) →
      ((reg st'.data .rax).toNat % 2 ^ 8 = 0 ∨
        (u' = 9 → PathOrd m0.dmem (q + BitVec.ofNat 64 j') l' → PathOrd m0.dmem p n)) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have pre : EqPre S' u u' (p + BitVec.ofNat 64 j) (q + BitVec.ofNat 64 j') l l' st.data :=
    { stk := hI.stack F hsp hS
      df := (by call_rule hI.df)
      a := by rw [hdi]; exact item_at F hI hS hsp ha ho i1
      b := by rw [hsi]; exact item_at F hI hS hsp hc ho' i2
      slot := hI.off F hsp hS hslot
      got := hI.word F hslot (fun _ _ ↦ id) hgot }
  refine Eventually.bind ((hE _ _ _ _ _ _).apply hpc pre) fun st2 ⟨hpc2, hsp2, e, hres⟩ ↦ ?_
  have hG : Within f m0 [] NoG := fun _ h ↦ h.elim
  refine cont st2 hpc2 (hsp2.trans (by rw [hsp])) (call_in F hI hsp hS e hG (fun _ h ↦ nomatch h) hkp) e.saved.1
    (fun o n v ho hw ↦ call_word F hsp hS e hG (fun _ h ↦ nomatch h) ho (fun _ h ↦ nomatch h) hw)
    (hres.imp id fun ⟨hu, hb⟩ h9 ho2 ↦ ?_)
  obtain ⟨rfl, hb'⟩ := hb (hu.trans h9)
  have h1 := i1.part (hu.trans h9)
  have h2 := i2.part h9
  exact ord_part ((ord_kept F hI ho h1).mp (ord_congr ((ord_kept F hI ho' h2).mpr ho2) hb')) h1

end

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} {a b x : Sym} {r o j sz v : Nat} {bs : BitVec 64}

/-- `sete`, `setne`: a boolean as the low byte. -/
theorem set_val {c : SBool} : ((Sym.bin .merge .W8 x (.ite c (.lit 1) (.lit 0))).eval env).toNat % 2 ^ 8 =
    if c.eval env then 1 else 0 := by
  refine lo_merge.trans ?_
  show (if c.eval env then (Sym.lit 1).eval env else (Sym.lit 0).eval env).toNat % 2 ^ 8 = _
  cases c.eval env <;> rfl

/-- **The root flag** of a path that is not empty: whether its first byte is `/`. -/
theorem root_val {d : DataMem} {p : BitVec 64} {n : Nat} (hn : 0 < n)
    (hb : (b.eval env).toNat % 2 ^ 8 = bts d p 0) {y : BitVec 64}
    (hy : y = (Sym.bin .merge .W8 x (.ite (.cmp .eq .W8 b (.lit 47)) (.lit 1) (.lit 0))).eval env) :
    ∃ h, y.toNat % 2 ^ 8 = h ∧ Pos d p n 0 1 h := by
  have h0 : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p
  refine ⟨_, rfl, Nat.zero_le _, .inl rfl, ?_, fun _ h ↦ ⟨hn, ?_⟩⟩
  · rw [hy, set_val]
    split <;> omega
  · rw [hy, set_val, byte_eq hb (by decide)] at h
    rw [h0]
    by_cases hc : bts d p 0 = 47
    · exact hc
    · rw [decide_eq_false hc] at h
      exact absurd h (by decide)

/-- The root flag of an empty path. -/
theorem root_zero {d : DataMem} {p : BitVec 64} {n : Nat} {y : BitVec 64} (hy : y = (Sym.lit 0).eval env) :
    ∃ h, y.toNat % 2 ^ 8 = h ∧ Pos d p n 0 1 h :=
  ⟨0, by rw [hy]; exact lit_lo (by decide), Nat.zero_le _, .inl rfl, Nat.zero_le _, fun _ h ↦ absurd h (by decide)⟩

/-- **A byte that a walk writes**, the byte `j` of a value. -/
theorem put1 (hm : Match env S m) (hb : env.regions[r]? = some (bs, sz)) (ho : o < sz)
    (hw : findWrite r o S.mem = some (x, j)) (hx : (byteOf (x.eval env) j).toNat = v) :
    WordAt m.dmem (bs + BitVec.ofNat 64 o) 1 v := by
  have h1 : m.dmem.get? (bs + BitVec.ofNat 64 o) = some (byteOf (x.eval env) j) := by
    rw [hm.mem r bs sz hb o ho]
    unfold memByte
    rw [hw]
  have h2 := wordAt_byte (d := m.dmem) (a := bs + BitVec.ofNat 64 o) (by rw [h1]; rfl)
  unfold bt at h2
  rwa [h1, Option.getD_some, hx] at h2

/-- A tag compared with `255`. -/
theorem tag_val (h : (a.eval env).toNat % 2 ^ 8 = v) :
    (SBool.cmp .eq .W8 a (.lit 18446744073709551615)).eval env = decide (v = 255) :=
  eq_val (w := .W8) h (by rw [lit_toNat (by decide)]; decide)

end

/-! ## Walks in the frame -/

section
variable [Kraken.Labels] {E : Env} {L : SState} {f c c' o n v s t h s' t' h' n' : Nat} {m0 m m1 : MachineData}
  {p q : BitVec 64} {l : List (Reg64 × Nat)}

/-- A word of the frame that a walk leaves. -/
theorem fw_leaf (hE : EnvOf E m (regsOf f m0 [] [])) (hm : Match E L m1) (ho : o + n ≤ f + 8)
    (hc : firstOverlap 0 o n L.mem = none) (hw : Fw f m0 m o n v) : Fw f m0 m1 o n v :=
  leaf_word hm (hE.at_ (r := 0) rfl) ho hc (by rw [hE.mem]; exact hw)

/-- **A word of the frame that a walk copies.** -/
theorem fw_copy (hE : EnvOf E m (regsOf f m0 [] [])) (hm : Match E L m1) {src : Nat} (ho : o + n ≤ f + 8)
    (hc : copyChk L o src n = true) (hw : Fw f m0 m src n v) : Fw f m0 m1 o n v := by
  have h1 : ∀ i < n, m1.dmem.get? (fr f m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      m.dmem.get? (fr f m0 + BitVec.ofNat 64 src + BitVec.ofNat 64 i) := fun i hi ↦ by
    have h2 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hw.1 i hi)
    rw [addr_add, hm.mem 0 (fr f m0) (f + 8) (hE.at_ rfl) (o + i) (by omega)]
    unfold memByte
    split at h2
    · rename_i r k w t h3
      obtain ⟨rfl, h4, h5, h6⟩ := of_decide_eq_true h2
      rw [h3]
      show some (byteOf (E.load 0 k w) t) = _
      rw [byteOf_load h4 h5, hE.base (r := 0) rfl, h6, ← addr_add, hE.mem, hy]
      rfl
    · exact absurd h2 (by decide)
  refine ⟨fun i hi ↦ by rw [h1 i hi]; exact hw.1 i hi, ?_⟩
  rw [← hw.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [h1 i (List.mem_range.mp hi)]

/-- A byte of the frame that a walk sets to a constant. -/
theorem fw_lit (hE : EnvOf E m (regsOf f m0 [] [])) (hm : Match E L m1) (ho : o < f + 8)
    (hc : findWrite 0 o L.mem = some (.lit v, 0)) (hv : v < 2 ^ 8) : Fw f m0 m1 o 1 v := by
  refine put1 hm (hE.at_ (r := 0) rfl) ho hc ?_
  show (UInt8.ofNat ((BitVec.ofNat 64 v).toNat / 2 ^ (8 * 0))).toNat = v
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide)), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    UInt8.toNat_ofNat', Nat.mod_eq_of_lt hv]

/-- A `Components` that a walk leaves. -/
theorem Cp.leaf (hC : Cp f m0 m c p n t h) (hE : EnvOf E m (regsOf f m0 [] [])) (hm : Match E L m1) (ho : c + 59 ≤ f)
    (hc : keepsChk L (cpWs c) = true) : Cp f m0 m1 c p n t h := by
  simp only [keepsChk, cpWs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  exact ⟨fw_leaf hE hm (by omega) c1 hC.ptr, fw_leaf hE hm (by omega) c2 hC.len, fw_leaf hE hm (by omega) c3 hC.front,
    fw_leaf hE hm (by omega) c4 hC.back, fw_leaf hE hm (by omega) c5 hC.root⟩

/-- **The iterators at a leaf that leaves them.** -/
theorem Two.leaf (h2 : Two f c c' m0 m p n q n' s t h s' t' h') (hE : EnvOf E m (regsOf f m0 [] []))
    (hm : Match E L m1) (ho : c + 59 ≤ f ∧ c' + 59 ≤ f) (hc : keepsChk L (cpWs c) = true)
    (hc' : keepsChk L (cpWs c') = true) (ht : firstOverlap 0 (c + 16) 1 L.mem = none) :
    Two f c c' m0 m1 p n q n' s t h s' t' h' :=
  ⟨h2.cp.leaf hE hm ho.1 hc, h2.cq.leaf hE hm ho.2 hc', h2.pp, h2.pq, fw_leaf hE hm (by omega) ht h2.tag⟩

/-- **The iterators at a leaf that starts the next round.** -/
theorem Two.again (h2 : Two f c c' m0 m p n q n' s 2 h s' t' h') (hE : EnvOf E m (regsOf f m0 [] []))
    (hm : Match E L m1) (ho : c + 59 ≤ f ∧ c' + 59 ≤ f) (hc : againChk L c h = true)
    (hc' : keepsChk L (cpWs c') = true) : Two f c c' m0 m1 p n q n' s 2 h s' t' h' := by
  simp only [againChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
  have hh := h2.pp.root
  exact ⟨⟨fw_copy hE hm (by omega) c1 h2.cp.ptr, fw_copy hE hm (by omega) c2 h2.cp.len,
    fw_lit hE hm (by omega) c3 (by decide), fw_lit hE hm (by omega) c4 (by decide),
    fw_lit hE hm (by omega) c5 (by omega)⟩,
    h2.cq.leaf hE hm ho.2 hc', h2.pp, h2.pq, fw_lit hE hm (by omega) c6 (by decide)⟩

/-- **A component that a walk copies.** -/
theorem Item.copy {u j l : Nat} (h1 : Item f m0 m o p n u j l) (hE : EnvOf E m (regsOf f m0 [] []))
    (hm : Match E L m1) (ho : c + 24 ≤ f) (hc : copyChk L c o 1 = true) (hc' : copyChk L (c + 8) (o + 8) 8 = true)
    (hc2 : copyChk L (c + 16) (o + 16) 8 = true) : Item f m0 m1 c p n u j l :=
  ⟨h1.ge, h1.le, fw_copy hE hm (by omega) hc h1.tag, fun h ↦ fw_copy hE hm (by omega) hc' (h1.ptr h),
    fun h ↦ fw_copy hE hm (by omega) hc2 (h1.len h), h1.part⟩

/-- A loaded byte of the frame. -/
theorem fw_load (hE : EnvOf E m (regsOf f m0 [] [])) (hw : Fw f m0 m o 1 v) :
    v < 2 ^ 8 ∧ ((Sym.load 0 o 1).eval E).toNat = v := by
  have hv : v < 2 ^ 8 := hw.2 ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 1) (by decide)
  exact ⟨hv, hE.loadN (r := 0) rfl hw (Nat.lt_trans hv (by decide))⟩

/-- The registers in a walk's environment. -/
theorem Rg.sym (hE : EnvOf E m (regsOf f m0 [] [])) : ∀ {l : List (Reg64 × Nat)}, Rg f m0 m l →
    AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval E) (l.map fun q ↦ (q.1, Sym.ptr 0 (q.2 : Int)))
  | [], _ => trivial
  | _ :: _, h => ⟨h.1.trans (hE.ptr (r := 0) rfl rfl).symm, Rg.sym hE h.2⟩

/-- The registers at a leaf. -/
theorem Rg.leaf (hE : EnvOf E m (regsOf f m0 [] [])) (hm : Match E L m1) :
    ∀ {l : List (Reg64 × Nat)}, rgChk L l = true → Rg f m0 m1 l
  | [], _ => trivial
  | q :: l, h => by
    simp only [rgChk, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨(hm.regs _ _ h.1).trans (hE.ptr (r := 0) rfl rfl), Rg.leaf hE hm h.2⟩

omit [Kraken.Labels] in
/-- The registers after a callee's return. -/
theorem Rg.back (hs : ∀ r, calleeSaved r = true → reg m1 r = reg m r) (hsp : rspOf m1 = fr f m0 + BitVec.ofNat 64 8) :
    ∀ {l : List (Reg64 × Nat)}, l.all (fun q ↦ calleeSaved q.1) = true → Rg f m0 m l → Rg f m0 m1 ((.rsp, 8) :: l) := by
  intro l hl h
  refine ⟨hsp, ?_⟩
  induction l with
  | nil => trivial
  | cons q l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    exact ⟨(hs _ hl.1).trans h.1, ih hl.2 h.2⟩

end

section
variable [Host] {S f lo k i : Nat} {rs : List (Nat × Reg64)} {kp : List Reg64} {m0 : MachineData} {st : MachineState}

/-- **A walk of the frame's own memory**, one goal per leaf. -/
theorem fwalk {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : NativeRustcX64.Placed code k)
    (F : Fn S f lo NoG rs m0) (hI : In S f NoG rs kp m0 st.data) {l : List (Reg64 × Nat)} (hl : Rg f m0 st.data l)
    {kn : List Write} {lv : List Leaf}
    (hw : run code jt cuts i (cutS [f + 8] [] (l.map fun q ↦ (q.1, Sym.ptr 0 (q.2 : Int))) [] kn) = some lv) (j : Nat)
    (hchk : lv.all (leafOk j [(0, 0, lo)] kp) = true) (hpc : st.pc = Host.addrOf (k + i))
    (hkn : AllOf (fun w ↦ w.r = 0 ∧ w.n = 1 ∧ ∃ v < 2 ^ 8, w.v = .lit v ∧ Fw f m0 st.data w.off 1 v) kn)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ E st', EnvOf E st.data (regsOf f m0 [] []) → Match E lf.S st'.data → CondsOk E lf.conds →
      lf.stop.Ok E k st' → In S f NoG rs kp m0 st'.data → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  refine In.walk hp F hI [] [] (fun _ h ↦ nomatch h) .nil (fun _ h ↦ nomatch h) hw j [] hchk ⟨rfl, trivial⟩ rfl hpc
    (fun E hE ↦ hl.sym hE) (fun _ _ ↦ trivial) (fun E hE w hw i hi ↦ ?_) (fun _ _ _ hq ↦ absurd hq inLim_nil)
    fun lf hlf E st' hE hh hI' _ ↦ mem_of_allOf cont hlf E st' hE hh.1 hh.2.1 hh.2.2 hI'
  obtain ⟨h1, h2, v, h3, h4, h5⟩ := mem_of_allOf hkn hw
  rw [h1, h4, hE.base (r := 0) rfl, hE.mem]
  refine WordAt.bytes (n := 1) (x := BitVec.ofNat 64 v) ?_ i (h2 ▸ hi)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h3 (by decide))]
  exact h5

end

end

end ProverAsm.Runtime.Topo.PathFwd
