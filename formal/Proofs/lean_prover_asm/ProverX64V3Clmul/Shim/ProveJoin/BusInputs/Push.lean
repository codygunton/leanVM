import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Lists
import ProverAsm.Heavy

/-!
# A table of the loop: its words

`row_words`: the thirteen words of a table that the loop copies to 480, with the numbers of its blocks and columns.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.LayoutTables (TableAt TableShape)
open ProverAsm.Model.Layout.Verifier (tablesRs)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

theorem tables_len : tablesRs.length = 6 ∧ ∀ i (h : i < tablesRs.length), tablesRs[i].columns.length = nS i ∧ tablesRs[i].flushes.push.length = nB i ∧ tablesRs[i].flushes.pull.length = nB i ∧ tablesRs[i].opcode = i ∧ tablesRs[i].padding.length = nS i := by
  decide +kernel

/-- The values of a table's thirteen words: the capacities and the buffers of its four `Vec`s and the lengths. -/
def rowV (t : Nat) (s : TableShape) (i : Nat) : Nat :=
  [s.columns.cap, s.columns.ptr.toNat, nS t, s.padding.cap, s.padding.ptr.toNat, nS t, s.flushes.push.buf.cap, s.flushes.push.buf.ptr.toNat, nB t, s.flushes.pull.buf.cap, s.flushes.pull.buf.ptr.toNat, nB t, t].getD i 0

theorem row_words {d : DataMem} {p : BitVec 64} {t : Nat} (ht : t < tablesRs.length) {s : TableShape} (h : TableAt d p tablesRs[t] s) : (∀ i < 13, WordAt d (p + BitVec.ofNat 64 (8 * i)) 8 (rowV t s i)) ∧ rowV t s 0 < 2 ^ 63 := by
  obtain ⟨⟨⟨a1, a2, a3, -, a5, -⟩, -⟩, ⟨b1, b2, b3, -⟩, -, ⟨⟨⟨c1, c2, c3, -⟩, -⟩, ⟨⟨e1, e2, e3, -⟩, -⟩⟩, g⟩ := h
  obtain ⟨n1, n2, n3, n4, n5⟩ := tables_len.2 t ht
  rw [n1] at a3; rw [n5] at b3; rw [n2] at c3; rw [n3] at e3; rw [n4] at g
  have w : ∀ {a : BitVec 64} {n : Nat}, UsizeAt d a n → WordAt d a 8 n := fun h ↦ ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h
  have r : ∀ x y : Nat, off (off p x) y = p + BitVec.ofNat 64 (x + y) := fun x y ↦ by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨fun i hi ↦ ?_, a5⟩
  have z : p + BitVec.ofNat 64 (8 * 0) = p := BitVec.add_zero p
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · rw [z]; exact w a1
  · exact w a2
  · exact w a3
  · exact w b1
  · exact (r 24 8) ▸ w b2
  · exact (r 24 16) ▸ w b3
  · exact w c1
  · exact (r 48 8) ▸ w c2
  · exact (r 48 16) ▸ w c3
  · exact (r 48 24) ▸ w e1
  · have := w e2
    rwa [r 48 24, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  · have := w e3
    rwa [r 48 24, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  · exact w g
  · omega

#guard_axioms row_words

/-- The place and the value of each word of table `t`, at 480 of the frame. -/
abbrev rowW (t : Nat) (s : TableShape) : List (Nat × Nat) := [(480, rowV t s 0), (488, rowV t s 1), (496, rowV t s 2), (504, rowV t s 3), (512, rowV t s 4), (520, rowV t s 5), (528, rowV t s 6), (536, rowV t s 7), (544, rowV t s 8), (552, rowV t s 9), (560, rowV t s 10), (568, rowV t s 11), (576, rowV t s 12)]

/-- The words at the head of the loop in table `t`. -/
abbrev headWs (tp : BitVec 64) (tc t : Nat) : List (Nat × Nat) := [(1280, aB t), (1728, aB t), (336, aC t)] ++ loopW tp tc
/-- The words in table `t`, up to its push side. -/
abbrev pushWs (tp : BitVec 64) (tc t : Nat) (s : TableShape) : List (Nat × Nat) := rowW t s ++ [(112, (tp + BitVec.ofNat 64 (104 * (t + 1))).toNat), (160, rowV t s 0)] ++ [(1728, aB t), (336, aC t)] ++ loopW tp tc
/-- The words after the push side: the first list's length is the new one. -/
abbrev pullWs (tp : BitVec 64) (tc t : Nat) (s : TableShape) : List (Nat × Nat) := (1280, aB (t + 1)) :: pushWs tp tc t s

theorem pairs_mem (v : Nat) : ∀ n o j : Nat, j < n → (⟨1, 16 * (o + j), 8, BusInputs.L v⟩ : Write) ∈ pairsW v o n
  | n + 1, o, 0, _ => List.mem_cons_self
  | n + 1, o, j + 1, h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by
      have := pairs_mem v n (o + 1) j (by omega)
      rwa [show o + 1 + j = o + (j + 1) by omega] at this))

theorem ofNat_lt {v : Nat} (h : v < 2 ^ 64) : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem word_ofNat {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : WordAt d a 8 (BitVec.ofNat 64 v).toNat := by rwa [ofNat_lt (word_lt h)]

/-- Words of eight bytes of a region of a template, at a literal offset. -/
theorem full_iff [Kraken.Labels] {E : Env} {cap : Sym} {c : BitVec 64} {n o : Nat} {b : Bool} (h : (fullC n cap o).eval E = b) (hc : cap.eval E = c) (ho : o ≤ c.toNat) (hn : n < 2 ^ 64) : b = true ↔ c.toNat < o + n := by
  refine (isG_iff h).trans ?_
  have e : (BusInputs.L n).eval E = BitVec.ofNat 64 n := rfl
  rw [e, ofNat_lt hn]
  by_cases h0 : o = 0
  · subst h0
    rw [ite_eq_left rfl, hc]
    omega
  · rw [ite_eq_right h0]
    have : (Sym.bin .sub .W64 cap (BusInputs.L o)).eval E = BitVec.ofNat 64 (c.toNat - o) := by
      rw [← sub_nat ho c.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hc]
      rfl
    rw [this, ofNat_lt (by have := c.isLt; omega)]
    omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own0 : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc t : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

/-- A first part of a held block is a region of a template. -/
theorem part_seen {f : Nat} (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st.data) {p : BitVec 64} {n z : Nat} (hb : (p, z) ∈ own) (hz : n ≤ z) (h0 : 0 < n) :
    Seen S m0 st.data.dmem (p, n) ∧ ∀ q, InRange p n q → InRegions own q := by
  have hx := own_seen H h hb
  have hw : p.toNat + z ≤ 2 ^ 64 := hx.noWrap
  have sub : ∀ q, InRange p n q → InRange p z q := fun q hq ↦ Nat.lt_of_lt_of_le hq hz
  exact ⟨⟨h0, show p.toNat + n ≤ 2 ^ 64 by omega, fun i hi ↦ hx.map i (by simp only at hi ⊢; omega), fun q hq ↦ hx.stack q (sub q hq)⟩, fun q hq ↦ ⟨_, hb, sub q hq⟩⟩

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

set_option maxHeartbeats 1000000 in
/-- **The head of the loop**: the table is copied to the frame; the first list has room, or `reserve` is called. -/
theorem Loop.head (hpl : Placed peCode k) (ht : t < 6) (h : Lp 2936 σ' own vP vQ vC (aB t) (aB t) (aC t) tp tc ss t (headWs tp tc t) st) (ht' : t < ss.length) (hpc : st.pc = Host.addrOf (k + 3801)) (r1 : reg st.data .rax = tp + BitVec.ofNat 64 (104 * t))
    (r2 : reg st.data .r13 = vP.ptr) (r3 : reg st.data .rbp = BitVec.ofNat 64 (aB t)) (r4 : reg st.data .r14 = BitVec.ofNat 64 (aB t)) (r5 : reg st.data .r12 = tp)
    (full : ∀ st', Lp 2944 σ' own vP vQ vC (aB t) (aB t) (aC t) tp tc ss t (pushWs tp tc t ss[t]) st' → st'.pc = Kraken.label! reserveL → retOf st'.data = Host.addrOf (k + 3839) → vP.cap.toNat < aB t + nB t → reg st'.data .rcx = 16#64 → reg st'.data .rdx = BitVec.ofNat 64 (nB t) →
      reg st'.data .rbx = BitVec.ofNat 64 (nB t) → reg st'.data .rsi = BitVec.ofNat 64 (aB t) → reg st'.data .rdi = fr m0 1264 → reg st'.data .r14 = BitVec.ofNat 64 (t + 2) → WordAt st'.data.dmem (fr m0 1280) 8 (aB t) → Eventually (step1 Host.exe) R st')
    (room : ∀ st', Lp 2936 σ' own vP vQ vC (aB t) (aB t) (aC t) tp tc ss t (pushWs tp tc t ss[t]) st' → st'.pc = Host.addrOf (k + 3823) → aB t + nB t ≤ vP.cap.toNat → reg st'.data .rbx = BitVec.ofNat 64 (nB t) → reg st'.data .rbp = BitVec.ofNat 64 (aB t) →
      reg st'.data .r10 = BitVec.ofNat 64 (t + 2) → reg st'.data .r13 = vP.ptr → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := h.now
  have hx : t < tablesRs.length := by rw [tables_six]; exact ht
  obtain ⟨w, wc⟩ := row_words hx (h.tabs t hx ht' (Nat.le_refl t))
  have w : ∀ i < 13, WordAt st.data.dmem (tp + BitVec.ofNat 64 (104 * t + 8 * i)) 8 (BitVec.ofNat 64 (rowV t ss[t] i)).toNat := fun i hi ↦ by
    have := word_ofNat (w i hi)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hb : (tp, 104 * tc) ∈ own := N.mem _ (by simp [loopXs])
  obtain ⟨sn, -⟩ := part_seen H N.kept (n := 624) hb (by have := h.six.2; omega) (by omega)
  have hrow : ∀ i : Nat, i < 13 → rowV t ss[t] i = (BitVec.ofNat 64 (rowV t ss[t] i)).toNat := fun i hi ↦ by
    have := (row_words hx (h.tabs t hx ht' (Nat.le_refl t))).1 i hi
    exact (ofNat_lt (word_lt this)).symm
  refine go H hpl N.kept (okHead t ht) [0, 0, vP.ptr, tp, vP.cap, BitVec.ofNat 64 (rowV t ss[t] 0), BitVec.ofNat 64 (rowV t ss[t] 1), 0, BitVec.ofNat 64 (rowV t ss[t] 3), BitVec.ofNat 64 (rowV t ss[t] 4), BitVec.ofNat 64 (rowV t ss[t] 5), BitVec.ofNat 64 (rowV t ss[t] 6),
    BitVec.ofNat 64 (rowV t ss[t] 7), 0, BitVec.ofNat 64 (rowV t ss[t] 9), BitVec.ofNat 64 (rowV t ss[t] 10), 0, 0, 0, 0, 0, 0, tp] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact sn) (List.pairwise_singleton _ _) (.inl rfl) N.reach
    ⟨r1.trans (by exact (ptr_eval (p := tp) _ 1 (104 * t) rfl).symm), r2, r3, r4, r5, trivial⟩
    ⟨h.hP.1, w 0 (by omega), w 1 (by omega), w 2 (by omega), w 3 (by omega), w 4 (by omega), w 5 (by omega), w 6 (by omega), w 7 (by omega), w 8 (by omega), w 9 (by omega), w 10 (by omega), w 11 (by omega), w 12 (by omega), trivial⟩
    rfl trivial trivial trivial ⟨trivial, rfl, trivial, trivial⟩ rfl ⟨fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, trivial⟩
  · have := (isE_iff G.conds.1).mp rfl
    have e := congrArg BitVec.toNat this
    rw [show (Sym.eval _ (.var 23)) = BitVec.ofNat 64 (rowV t ss[t] 0) from rfl, ← hrow 0 (by omega), show (Sym.eval _ none1) = BitVec.ofNat 64 18446744073709551615 from rfl, ofNat_lt (by decide)] at e
    omega
  all_goals
    obtain ⟨N1, o1⟩ := N.walk H G hk rfl rfl
    have f1 : FrSame m0 headW st.data.dmem st1.data.dmem := G.frame.mono rfl
    have W := G.words
    have hrw : Ws m0 st1.data.dmem (rowW t ss[t] ++ [(112, (tp + BitVec.ofNat 64 (104 * (t + 1))).toNat), (160, rowV t ss[t] 0)]) := fun p hp ↦ by
      have hc : ∀ i : Nat, i < 13 → ∀ {a : BitVec 64}, WordAt st1.data.dmem a 8 (BitVec.ofNat 64 (rowV t ss[t] i)).toNat → WordAt st1.data.dmem a 8 (rowV t ss[t] i) := fun i hi a h ↦ by rwa [← hrow i hi] at h
      obtain ⟨y0, y14, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, -⟩ := W
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl
      · exact hc 0 (by omega) y1
      · exact hc 1 (by omega) y2
      · exact hc 2 (by omega) y3
      · exact hc 3 (by omega) y4
      · exact hc 4 (by omega) y5
      · exact hc 5 (by omega) y6
      · exact hc 6 (by omega) y7
      · exact hc 7 (by omega) y8
      · exact hc 8 (by omega) y9
      · exact hc 9 (by omega) y10
      · exact hc 10 (by omega) y11
      · exact hc 11 (by omega) y12
      · exact hc 12 (by omega) y13
      · exact (congrArg (fun v : BitVec 64 ↦ WordAt st1.data.dmem (fr m0 112) 8 v.toNat) (ptr_eval (p := tp) _ 1 (104 * (t + 1)) rfl)).mp y0
      · exact hc 0 (by omega) y14
    have h1 := (h.keep (ws' := [(1728, aB t), (336, aC t)] ++ loopW tp tc) N1 f1 o1 (fun _ hp ↦ List.mem_cons_of_mem _ hp) rfl).add hrw
    have hi := (full_iff G.conds.1 (c := vP.cap) rfl h.P.room (by have := srcB_at t ht; have := a_small (t + 1) (by omega); omega)).symm
    have hg := G.regs
  · exact full st1 h1 G.pc.1 G.pc.2 (hi.mpr rfl) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 (hg.2.2.2.2.1.trans (fp_eval H rfl 1264)) hg.2.2.2.2.2.2.1 (f1.word rfl (by omega) (h.ws (1280, aB t) List.mem_cons_self))
  · exact room st1 h1 G.pc (Nat.not_lt.mp fun hx ↦ Bool.false_ne_true (hi.mp hx)) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.2.1

end

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
