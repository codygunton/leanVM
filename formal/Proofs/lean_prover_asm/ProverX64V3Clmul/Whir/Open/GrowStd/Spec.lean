module

public import ProverX64V3Clmul.Whir.Open.GrowStd.Facts
import all ProverX64V3Clmul.Whir.Open.GrowStd.Checks
import ProverAsm.Heavy

/-!
# The standard library's `finish_grow` meets its contract

`s0`: the layout is right. `s25`, `s56`: `realloc`, or `malloc` where there is no old block. `s79`, `s88`: the answer. `s90`, `s95`: the return. `fin_spec`.
-/

namespace ProverX64V3Clmul.Whir.Open.GrowStd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Runtime.FinishGrowStd (code entryLabel)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Statement.Commit.X64 (Regions InRegions OffStack)

set_option Elab.async false

public section

section
variable [Host] {x : Fx} {v : Cx} {r : BitVec 64} {k : Nat} {g : Nat → BitVec 64} {st : MachineState} {new : List (BitVec 64 × Nat)}

omit [Host] in
/-- The bytes of a function's blocks after a step that writes none of them. -/
theorem _root_.ProverX64V3Clmul.Whir.Open.HeapWalk.Same.blk {d d' : DataMem} {W : BitVec 64 → Prop} (h : Same x new d d' W) {c : BitVec 64 × Nat} (hc : c ∈ new) {q : BitVec 64} (hq : InRange c.1 c.2 q) (hW : ¬ W q) : d'.get? q = d.get? q :=
  h q (.inr (.inr ⟨c, hc, hq⟩)) hW

theorem Ans.step {q : BitVec 64} {d d' : MachineData} {W : BitVec 64 → Prop} (h : Ans x v new q d) (hn : v.n0 ≤ v.n) (hs : Same x new d.dmem d'.dmem W) (hW : ∀ c ∈ new, ∀ q, InRange c.1 c.2 q → ¬ W q) :
    Ans x v new q d' := by
  rcases h with ⟨h1, why, rfl, h3⟩ | ⟨h1, h2, rfl, h4⟩
  · exact .inl ⟨h1, why, rfl, fun z ⟨c, hc, hz⟩ ↦ (hs.blk hc hz (hW c hc z hz)).trans (h3 z ⟨c, hc, hz⟩)⟩
  · refine .inr ⟨h1, h2, rfl, fun i hi ↦ ?_⟩
    have hz : InRange q v.n (q + BitVec.ofNat 64 i) := inRange_lt (by omega)
    exact (hs.blk (List.mem_singleton_self _) hz (hW _ (List.mem_singleton_self _) _ hz)).trans (h4 i hi)

theorem s0 (hp : Placed code k) (hv : Ok' x v r) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hab : a * b = v.n) (g5 : g 5 = r) (g8 : g 8 = BitVec.ofNat 64 v.al) (g18 : g 18 = gotAddr "malloc")
    (g34 : g 34 = gotAddr "realloc") (g9 : g 9 = BitVec.ofNat 64 a) (g2 : g 2 = BitVec.ofNat 64 b) (hold : (g 4 = 0 ∧ v.old = [] ∧ v.n0 = 0) ∨ (g 4 ≠ 0 ∧ g 3 = v.p ∧ v.old = [(v.p, v.n0)]))
    (h : HAt x k c0 v.old (fun _ d ↦ OldB x v d) g st) : Eventually (step1 Host.exe) (fun st' ↦ ∃ g', HAt x k c25 v.old (F25 x v r) g' st') st := by
  have h1 := hv.al; have h2 := hv.n
  have n1 : (Sym.bin .mul .W64 (.var 9) (.var 2)).eval (c0.envAt k g st.data) = BitVec.ofNat 64 v.n := (nv_mulv (gv g9) (gv g2)).trans (num_eq hab)
  have b1 : (Sym.bin .sub .W64 (.lit 9223372036854775808) (.var 8)).eval (c0.envAt k g st.data) = BitVec.ofNat 64 (9223372036854775808 - v.al) := nv_sub (nv_lit _) (gv g8) (by omega)
  have q := nv_over (.bin .sub .W64 (.lit 9223372036854775808) (.var 8)) (.bin .mul .W64 (.var 9) (.var 2)) (over_f n1 b1 (by omega) (by omega)) (nv_mulC (E := c0.envAt k g st.data) (a := .var 9) (b := .var 2) g9 g2 ha hb (by omega))
  refine h.at2.walk hp w0 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ ?_, trivial⟩
  · exact ⟨_, h.to hv.ok (F25.good hv) hv.F hl e0 fun hp1 hs ↦
      { g5 := g5, g8 := g8, g18 := g18, g34 := g34, g20 := n1, old := hold, same := fun z ⟨c, hc, hz⟩ ↦ (hs.blk hc hz noW).trans (h.p z ⟨c, hc, hz⟩) }⟩
  · exact absurd (q.symm.trans hl.2.1.1) (by decide)

/-- The comparison of the alignment with the size. -/
theorem le_t {E : Env} (g8 : (Sym.var 8).eval E = BitVec.ofNat 64 v.al) (g20 : (Sym.var 20).eval E = BitVec.ofNat 64 v.n) (h : v.al ≤ v.n) (hn : v.n < 2 ^ 64) :
    (SBool.or (.cmp .ult .W64 (.var 8) (.var 20)) (.cmp .eq .W64 (.var 8) (.var 20))).eval E = true := by
  show (SBool.eval E _ || SBool.eval E _) = true
  rw [nv_lt g8 g20 (by omega) hn, nv_eq g8 g20 (by omega) hn, ← Bool.decide_or, decide_eq_true_eq]
  omega

/-- **`malloc`**, where there is no old block. -/
theorem s56 (hp : Placed code k) (hv : Ok' x v r) {S0 : Nat} (hlib : MallocSpec x.rt S0) (hS : S0 + 80 ≤ x.S) (h : HAt x k c56 v.old (fun g _ ↦ F56 v r g) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ new' g', HAt x k c88 new' (F79 x v r new') g' st') st := by
  have f := h.p
  have h1 := hv.al; have h2 := hv.n
  have n20 : (Sym.var 20).eval (c56.envAt k g st.data) = BitVec.ofNat 64 v.n := gv f.g20
  have q1 := nv_eq ((nv_and2 n20 n20).trans (num_eq (Nat.and_self _))) (nv_lit 0) (by omega) (by decide)
  have q2 := le_t (v := v) (E := c56.envAt k g st.data) (gv f.g8) n20 h2.1 (by omega)
  refine h.at2.walk hp w56 ⟨trivial, rfl, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · have := isT q1 hl.2.1.1; omega
  · have hrdi : (reg st1.data .rdi).toNat = v.n := by
      rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r56b, n20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine (h.malloc hv.ok hl.1 hl.2.2 (Stp := fun _ ↦ False) hlib (by rw [hv.F]; exact hS) r56a hrdi (by omega) rfl (σ := []) (res := [(.rax, 21)]) (lim := []) (hv.F.symm ▸ e56)
      (P' := fun new' ↦ F79 x v r new') fun d2 new' hg hp2 hs ↦ ?_).mono fun st2 h2 ↦ by
        obtain ⟨new', h2⟩ := h2.resolve_right id
        exact ⟨new', _, h2⟩
    have hF : F79 x v r new' (gC [] [(.rax, 21)] [] (c56.envAt k g st.data) d2) d2 :=
      { g5 := f.g5, g8 := f.g8, g18 := f.g18, g34 := f.g34, g20 := f.g20
        ans := hg.imp (fun ⟨e1, e2, why⟩ ↦ ⟨e1, why, e2, fun z ⟨c, hc, _⟩ ↦ by rw [f.none.1] at hc; cases hc⟩) fun ⟨e1, e2, e3, _⟩ ↦
          ⟨e1, e2, by rw [e3, f.none.1]; rfl, fun i hi ↦ by rw [f.none.2] at hi; omega⟩ }
    exact ⟨(F88.good (k := k) hv _ _ hF hp2).1, fun _ h ↦ absurd h List.not_mem_nil, hF⟩
  · exact absurd (q2.symm.trans hl.2.1.1) (by decide)

/-- `realloc`'s answer. -/
@[expose] def Realloced (rt : Runtime) (S : Nat) (σ : RtState) (n0 : Nat) (m m' : MachineData) : Prop :=
  (∃ σ', ((reg m' .rax = 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ Host.refuses) ∨
    (reg m' .rax ≠ 0 ∧ RtPostRel rt S σ σ' (InRange (reg m .rdi) n0) (InRange (reg m .rdi) n0) m m' ∧ Handed S σ σ' (InRange (reg m .rdi) n0) m m' (reg m' .rax) (reg m .rsi).toNat ∧
      MallocAligned (reg m .rsi).toNat (reg m' .rax) ∧ BytesAt m'.dmem (reg m' .rax) (NativeRustcX64.bytesOf m.dmem (reg m .rdi) (min n0 (reg m .rsi).toNat)) ∧
      σ'.live = (reg m' .rax, (reg m .rsi).toNat) :: σ.live.erase (reg m .rdi, n0))) ∧ HoleKept m m') ∧ m'.df = false

/-- **`realloc`**, or there is no old block. -/
theorem s25 (hp : Placed code k) (hv : Ok' x v r) {S0 : Nat} (hre : ReallocSpec x.rt S0) (hS : S0 + 80 ≤ x.S) (h : HAt x k c25 v.old (F25 x v r) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', HAt x k c56 v.old (fun g _ ↦ F56 v r g) g' st') ∨ ∃ new' g', HAt x k c79 new' (F79 x v r new') g' st') st := by
  have f := h.p
  have hx := hv.ok
  have h1 := hv.al; have h2 := hv.n
  have n20 : (Sym.var 20).eval (c25.envAt k g st.data) = BitVec.ofNat 64 v.n := gv f.g20
  have q0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 4) (.var 4)) (.lit 0)).eval (c25.envAt k g st.data) = decide (g 4 = 0) := by
    rw [ChunkWalk.ev_eq, decide_eq_decide]
    show BinOp.apply .and .W64 (g 4) (g 4) = 0#64 ↔ _
    rw [ChunkWalk.and64, BitVec.and_self]
    exact Iff.rfl
  have q2 := le_t (v := v) (E := c25.envAt k g st.data) (gv f.g8) n20 h2.1 (by omega)
  refine h.at2.walk hp w25 ⟨trivial, rfl, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · have e := isT q0 hl.2.1.1
    exact ⟨_, h.to hv.ok (F56.good hv) hv.F hl e25a fun hp1 hs ↦
      { g5 := f.g5, g8 := f.g8, g18 := f.g18, g34 := f.g34, g20 := f.g20, none := (f.old.resolve_right fun h ↦ h.1 e).2 }⟩
  · have e := isF q0 hl.2.1.2.1
    obtain ⟨-, g3, hold⟩ := f.old.resolve_left fun h ↦ e h.1
    have hS' : S0 + x.F ≤ x.S := by rw [hv.F]; exact hS
    obtain ⟨hp1, hs1⟩ := h.leaf hx (lim := []) hl.1 (by rw [hv.F]; decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
    obtain ⟨⟨σr, hh⟩, hdf⟩ := id hp1
    have hr := h.rsp hl.1 r25a
    obtain ⟨c1, c2⟩ := hx.callee hr hS' hh hdf
    have hc : (v.p, v.n0) ∈ v.old := by rw [hold]; exact List.mem_singleton_self _
    have hlv := hh.mem_live hc
    have hcl := hh.rtAt.2.1.2.2 _ hlv
    have hrdi : reg st1.data .rdi = v.p := (hl.1.regs .rdi _ r25b).trans g3
    have hrsi : (reg st1.data .rsi).toNat = v.n := by rw [show reg st1.data .rsi = _ from hl.1.regs .rsi _ r25c, n20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hst : OldB x v st1.data := fun z ⟨c, hc, hz⟩ ↦ (hs1.blk hc hz noW).trans (f.same z ⟨c, hc, hz⟩)
    have eold : (fun q ↦ False ∨ InRegions v.old q) = InRange v.p v.n0 := by
      funext q
      rw [hold]
      exact propext ⟨fun h ↦ by obtain ⟨c, hc, h⟩ := h.resolve_left id; rwa [List.mem_singleton.mp hc] at h, fun h ↦ .inr ⟨_, List.mem_singleton_self _, h⟩⟩
    have eold' : InRegions v.old = InRange v.p v.n0 := by rw [← eold]; funext q; exact propext ⟨.inr, fun h ↦ h.resolve_left id⟩
    refine (h.call hx hl.1 hl.2.2 (B := c79) (Stp := fun _ ↦ False) (Qc := Realloced x.rt S0 σr v.n0) (fun m hm ↦ (hre σr v.n0 m hm).mono fun _ h ↦ .inl h)
      ⟨c1, by rw [hrdi]; exact hlv, by rw [hrdi]; exact hcl.1, by rw [hrdi]; exact hcl.2.1, fun i hi hq ↦ ?_, by rw [hrsi]; omega, c2⟩ rfl (σ := []) (res := [(.rax, 21)]) (resM := []) (lim := [])
      (clim := []) (hv.F.symm ▸ e25b) (kp := []) (fun _ h ↦ absurd h List.not_mem_nil) (h.regs.noblk rfl) (W := InRange v.p v.n0) (fun q hq ↦ ?_) (P' := fun new' ↦ F79 x v r new') fun d2 hq ↦ ?_).mono
      fun st2 h2 ↦ by
        obtain ⟨new', h2⟩ := h2.resolve_right id
        exact .inr ⟨new', _, h2⟩
    · rw [hrdi] at hq
      exact (hx.base_off (hp1.byte hc (inRange_lt (a := v.p) hi)).2).1 (.inl ((hx.low hr hS').2 hq))
    · have hb := hx.base_off (h.hp.byte hc hq).2
      refine .inr ⟨fun hf ↦ hb.1 (.inl (hx.fr hf)), hb.2, fun j b n hj hbj hq' ↦ ?_⟩
      rcases (h.regs.noblk (kp := []) rfl).get j b n hj hbj with ⟨-, -, -, -, hR⟩ | ⟨-, ⟨-, -, hR⟩ | ⟨y, hy, hR⟩⟩
      · obtain ⟨i, hi, rfl⟩ := exists_off (b := (b, n)) hq'
        exact hb.2 (hR i hi)
      · obtain ⟨i, hi, rfl⟩ := exists_off (b := (b, n)) hq'
        exact hb.1 (.inr (hR i hi))
      · cases hy
    · obtain ⟨⟨σ', ha, -⟩, hdf'⟩ := hq
      rw [hrdi, hrsi] at ha
      have key : ∃ new', Eff x [] new' st1.data d2 (InRange v.p v.n0) ∧ Ans x v new' (reg d2 .rax) d2 := by
        rcases ha with ⟨e0, hpost, hl0, why⟩ | ⟨e0, hpost, hh2, hal, hby, hl0⟩
        · have hE := Eff.inplace hx hr hS' hh hdf hpost hl0 (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) hdf'
          refine ⟨v.old, hE.less (fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ h.elim, .inl ⟨e0, why, rfl, fun z ⟨c, hc, hz⟩ ↦ ?_⟩⟩
          exact (hE.same z (.inr (.inr (.inr ⟨c, hc, hz⟩))) id).trans (hst z ⟨c, hc, hz⟩)
        · have hsw : Swapped x.rt S0 σr (fun _ ↦ False) v.old (reg d2 .rax, v.n) st1.data d2 := by
            refine .of (by rw [eold, eold']; exact hpost) hh.rtAt.2.1 (fun c hc ↦ hh.mem_live hc) (.inr ⟨_, hold⟩) (by rw [hold]; exact hl0) (.inr fun b hb ↦ ?_) (fun _ h ↦ h.elim) hdf'
            obtain rfl := List.mem_singleton.mp hb
            rw [show ProverAsm.Statement.TranscriptTier.InRegions v.old = InRange v.p v.n0 from eold']
            exact hh2
          obtain ⟨hE, -⟩ := Eff.swap (kp := []) hx hr hS' hh hdf hsw (fun _ h ↦ h) (fun y ↦ by simp) fun _ h ↦ h.elim
          refine ⟨_, hE.less (fun _ h ↦ h) fun q hq ↦ (congrFun eold q).mp hq, .inr ⟨e0, hal, rfl, fun i hi ↦ ?_⟩⟩
          have hm := Nat.min_eq_left h2.2.2
          rw [hm] at hby
          exact (bytes_moved hby hcl.1 i hi).trans (hst _ ⟨_, hc, inRange_lt (a := v.p) hi⟩)
      obtain ⟨new', hE, hA⟩ := key
      have hF : F79 x v r new' (gC [] [(.rax, 21)] [] (c25.envAt k g st.data) d2) d2 := { g5 := f.g5, g8 := f.g8, g18 := f.g18, g34 := f.g34, g20 := f.g20, ans := hA }
      exact ⟨new', hE, (F79.good (k := k) hv _ _ hF hE.hp).1, fun _ h ↦ absurd h List.not_mem_nil, fun _ ↦ hF⟩
  · exact absurd (q2.symm.trans hl.2.1.1) (by decide)

/-- The answer's place: the new block, or the failure. -/
abbrev Next (x : Fx) (k : Nat) (v : Cx) (r : BitVec 64) (new : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  (∃ g, g 21 ≠ 0 ∧ HAt x k c90 new (F79 x v r new) g st) ∨ ∃ g, g 21 = 0 ∧ HAt x k c95 new (F79 x v r new) g st

theorem null_eq {E : Env} {g : Nat → BitVec 64} (hE : E.vars = g) : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 21) (.var 21)) (.lit 0)).eval E = decide (g 21 = 0) := by
  subst hE
  rw [ChunkWalk.ev_eq, decide_eq_decide]
  show BinOp.apply .and .W64 (E.vars 21) (E.vars 21) = 0#64 ↔ _
  rw [ChunkWalk.and64, BitVec.and_self]
  exact Iff.rfl

theorem s79 (hp : Placed code k) (hv : Ok' x v r) (h : HAt x k c79 new (F79 x v r new) g st) : Eventually (step1 Host.exe) (Next x k v r new) st := by
  have f := h.p
  have q := nv_not (null_eq (E := c79.envAt k g st.data) rfl)
  refine h.at2.walk hp w79 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ (.inl ⟨_, isT q hl.2.1.1, h.to hv.ok (F90.good hv) hv.F hl e79a fun hp1 hs ↦ ?_⟩),
    fun st' hl ↦ .done _ (.inr ⟨_, Decidable.not_not.mp (isF q hl.2.1.1), h.to hv.ok (F95.good hv) hv.F hl e79b fun hp1 hs ↦ ?_⟩), trivial⟩ <;>
  exact { g5 := f.g5, g8 := f.g8, g18 := f.g18, g34 := f.g34, g20 := f.g20, ans := f.ans.step hv.n.2.2 hs fun _ _ _ _ ↦ noW }

theorem s88 (hp : Placed code k) (hv : Ok' x v r) (h : HAt x k c88 new (F79 x v r new) g st) : Eventually (step1 Host.exe) (Next x k v r new) st := by
  have f := h.p
  have q := null_eq (E := c88.envAt k g st.data) rfl
  refine h.at2.walk hp w88 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ (.inr ⟨_, isT q hl.2.1.1, h.to hv.ok (F95.good hv) hv.F hl e88a fun hp1 hs ↦ ?_⟩),
    fun st' hl ↦ .done _ (.inl ⟨_, isF q hl.2.1.1, h.to hv.ok (F90.good hv) hv.F hl e88b fun hp1 hs ↦ ?_⟩), trivial⟩ <;>
  exact { g5 := f.g5, g8 := f.g8, g18 := f.g18, g34 := f.g34, g20 := f.g20, ans := f.ans.step hv.n.2.2 hs fun _ _ _ _ ↦ noW }

/-- What the return gives. -/
def Out (x : Fx) (v : Cx) (r : BitVec 64) (new : List (BitVec 64 × Nat)) (q : BitVec 64) (w0 w1 : Nat) (st' : MachineState) : Prop :=
  st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = x.m0.regs.get64 r) ∧ Hp x new st'.data ∧
    SameOutside x.m0.dmem st'.data.dmem (fun q ↦ x.σ0.own q ∨ scratch x.m0 x.S q ∨ x.Wr q ∨ (x.m0.dmem.get? q).isNone ∨ InRegions x.gv q) ∧
    WordAt st'.data.dmem r 8 w0 ∧ WordAt st'.data.dmem (r + BitVec.ofNat 64 8) 8 w1 ∧ Ans x v new q st'.data

theorem s90 (hp : Placed code k) (hv : Ok' x v r) (h : HAt x k c90 new (F79 x v r new) g st) : Eventually (step1 Host.exe) (Out x v r new (g 21) 0 (g 21).toNat) st := by
  have f := h.p
  refine h.at2.walk hp w90 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.leave hv.ok hl.1 (lim := [(3, 0, 24)]) hl.2.2 (hv.F.symm ▸ e90) (by decide)
  have w0 := HAt.wroteW hl.1 (r := 3) (o := 0) (sz := 24) (b := g 5) rfl (by decide) f90a
  have w1 := HAt.wroteW hl.1 (r := 3) (o := 8) (sz := 24) (b := g 5) rfl (by decide) f90b
  rw [f.g5] at w0 w1
  exact ⟨h1, h2, h3, h4, h6, by rw [BitVec.add_zero] at w0; exact w0, w1, f.ans.step hv.n.2.2 h5 fun c hc ↦ offWr hv.ok h.hp hc (r := 3) rfl (by rw [f.g5]; exact hv.r) (Nat.le_refl _)⟩

theorem s95 (hp : Placed code k) (hv : Ok' x v r) (h : HAt x k c95 new (F79 x v r new) g st) : Eventually (step1 Host.exe) (Out x v r new (g 21) 1 v.al) st := by
  have f := h.p
  have h1 := hv.al
  refine h.at2.walk hp w95 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.leave hv.ok hl.1 (lim := [(3, 0, 24)]) hl.2.2 (hv.F.symm ▸ e95) (by decide)
  have w0 := HAt.wroteW hl.1 (r := 3) (o := 0) (sz := 24) (b := g 5) rfl (by decide) f95a
  have w1 := HAt.wroteW hl.1 (r := 3) (o := 8) (sz := 24) (b := g 5) rfl (by decide) f95b
  rw [show ((Sym.var 8).eval (c95.envAt k g st.data)).toNat = v.al by rw [gv f.g8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]] at w1
  rw [f.g5] at w0 w1
  exact ⟨h1, h2, h3, h4, h6, by rw [BitVec.add_zero] at w0; exact w0, w1, f.ans.step hv.n.2.2 h5 fun c hc ↦ offWr hv.ok h.hp hc (r := 3) rfl (by rw [f.g5]; exact hv.r) (Nat.le_refl _)⟩

end

/-! ## The contract -/

/-- The call at `m`. -/
@[expose] def fx [Host] (rt : Runtime) (σ : RtState) (m : MachineData) (S : Nat) (v : Cx) : Fx :=
  { Fx.of rt σ m S 80 ["malloc", "realloc"] [] [(reg m .rdi, 24)] with gv := v.old }

/-- The ghosts of the GOT slots at the entry. -/
@[expose] def gots [Host] (j : Nat) : BitVec 64 := if j = 34 then gotAddr "realloc" else gotAddr "malloc"

section
variable [Host] {rt : Runtime} {k S S0 : Nat}

theorem ok_of {σ : RtState} {m : MachineData} {v : Cx} (h : FinPre rt S σ v m) (hS : 80 ≤ S) : Ok' (fx rt σ m S v) v (reg m .rdi) := by
  have hrt := h.rt
  have hok := Fx.of_ok (rt := rt) (gots := ["malloc", "realloc"]) (rds := []) hrt h.rule hS (by decide) (by decide) h.reg_ fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact h.out
  have hgot : ∀ l ∈ ["malloc", "realloc"], l ∈ runtimeSyms → In (fx rt σ m S v).Rd (gotAddr l) 8 := fun l hl hl' ↦
    Fx.of_got (F := 80) (S := S) (rds := []) (wrs := [(reg m .rdi, 24)]) hrt hl hl'
  obtain ⟨h1, h2, h3⟩ := in_region h.reg_ (List.mem_singleton_self _) (by show 0 < 24; decide)
  refine { ok := hok.give fun q hq ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩, F := rfl, gv := rfl, got := hgot _ (by decide) (by decide), got' := hgot _ (by decide) (by decide),
           r := ⟨h1, h2, h3⟩, al := h.al, n := h.n }
  · rcases hs with hs | ⟨r, hr, hs⟩
    · exact (h.off q hq).1 hs
    · obtain rfl := List.mem_singleton.mp hr; exact (h.off q hq).2 hs
  · rcases hs with ⟨l, hl, hs⟩ | ⟨r, hr, -⟩
    · obtain ⟨i, hi, rfl⟩ := exists_off (b := (gotAddr l, 8)) hs
      obtain ⟨c, hc, hq⟩ := hq
      refine hrt.2.2.2.2.1.2.1 c (h.live c hc) l ?_ i hi hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> decide
    · cases hr

/-- **The standard library's `finish_grow` meets its contract.** -/
theorem fin_spec (hp : Placed code k) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hS : S0 + 80 ≤ S) : FinSpec rt S := by
  intro σ v m hpre
  rw [show Kraken.label! entryLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have hv := ok_of hpre (by omega)
  have hrt := hpre.rt
  obtain ⟨a, b, ha, hb, g9, g2, hab⟩ := hpre.size
  have hp0 : Hp (fx rt σ m S v) v.old m := Hp.start (x := fx rt σ m S v) ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩ hpre.live hpre.rule.2
  have h18 : g0 (fx rt σ m S v) gots 18 = gotAddr "malloc" := rfl
  have h34 : g0 (fx rt σ m S v) gots 34 = gotAddr "realloc" := rfl
  have hR : HeapWalk.Regs (fx rt σ m S v) c0 v.old (g0 (fx rt σ m S v) gots) :=
    (L0.cut_shape _ _ _ _ _ _ _ _ _).good rfl (by decide) hv.ok hp0 ⟨by show In _ (g0 _ _ 18) 8; rw [h18]; exact hv.got, by show In _ (g0 _ _ 34) 8; rw [h34]; exact hv.got', trivial⟩ trivial trivial .nil trivial
  have h0 : HAt (fx rt σ m S v) k c0 v.old (fun _ d ↦ OldB (fx rt σ m S v) v d) (g0 (fx rt σ m S v) gots) ⟨m, Host.addrOf k⟩ := by
    refine .enter hv.ok hp0 hR rfl rfl rfl (fun w hw ↦ ?_) (fun p hp ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ ↦ rfl
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl rfl
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inr (got_word hrt (by decide) (A := c0) (r := 1) (n := 8) rfl)
        · obtain rfl := List.mem_singleton.mp hw
          exact .inr (got_word hrt (by decide) (A := c0) (r := 2) (n := 8) rfl)
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact Env.base_eq (show (c0.regions _)[1]? = some (_, 8) from rfl)
      · obtain rfl := List.mem_singleton.mp hp
        exact Env.base_eq (show (c0.regions _)[2]? = some (_, 8) from rfl)
  have hW : (fx rt σ m S v).Wr = InRange (reg m .rdi) 24 := by
    funext q
    exact propext ⟨fun ⟨r, hr, h⟩ ↦ by rwa [List.mem_singleton.mp hr] at h, fun h ↦ ⟨_, List.mem_singleton_self _, h⟩⟩
  refine (s0 hp hv ha hb hab rfl hpre.r8 h18 h34 g9 g2 hpre.old h0).bind fun st1 ⟨g1, h1⟩ ↦ ?_
  have hnext : Eventually (step1 Host.exe) (fun st ↦ ∃ new, Next (fx rt σ m S v) k v (reg m .rdi) new st) st1 := (s25 hp hv hre hS h1).bind fun st2 h2 ↦ by
    rcases h2 with ⟨g2, h2⟩ | ⟨new, g2, h2⟩
    · exact (s56 hp hv hmal hS h2).bind fun st3 ⟨new, g3, h3⟩ ↦ (s88 hp hv h3).mono fun _ h ↦ ⟨new, h⟩
    · exact (s79 hp hv h2).mono fun _ h ↦ ⟨new, h⟩
  refine hnext.bind fun st2 ⟨new, h2⟩ ↦ ?_
  rcases h2 with ⟨g2, hq, h2⟩ | ⟨g2, hq, h2⟩
  · refine (s90 hp hv h2).mono fun st3 ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ ↦ ⟨e1, e2, e4.2, .inr ⟨g2 21, e6, e7, hq, ?_⟩⟩
    obtain ⟨-, hal, rfl, hby⟩ := e8.resolve_left fun h ↦ hq h.1
    have := e4.swapped e3 e5
    rw [hW] at this
    exact ⟨hal, this, hby⟩
  · refine (s95 hp hv h2).mono fun st3 ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ ↦ ⟨e1, e2, e4.2, .inl ⟨e6, e7, (e8.resolve_right fun h ↦ h.1 hq).2.1, ?_⟩⟩
    obtain ⟨-, -, rfl, hsm⟩ := e8.resolve_right fun h ↦ h.1 hq
    have := e4.unchanged hpre.live e3 e5 hsm
    rw [hW] at this
    exact this

end

end

#guard_axioms fin_spec

end ProverX64V3Clmul.Whir.Open.GrowStd
