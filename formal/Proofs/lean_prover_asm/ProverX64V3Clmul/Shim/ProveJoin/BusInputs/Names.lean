import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Sides
import ProverAsm.Heavy

/-!
# A table of the loop: the names that begin with cnt

`Loop.names`: from 4033 the code goes over the table's column names and counts those whose first three bytes are `cnt`, by `bcmp`; at 4069 RBX has their number, `nC t`.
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

/-- The column names of table `t`. -/
def colsT (t : Nat) : List String := ((tablesRs[t]?).map (·.columns)).getD []
/-- The name begins with `cnt`. -/
def isCnt (s : String) : Bool := s.toUTF8.toList.take 3 == [99, 110, 116]
/-- How many of the first `i` names do. -/
def cntTo (t i : Nat) : Nat := (colsT t).take i |>.countP isCnt

theorem cnt_all : ∀ t < 6, (colsT t).length = nS t ∧ 0 < nS t ∧ nS t < 200 ∧ cntTo t (nS t) = nC t := by decide +kernel

theorem cnt_succ {t i : Nat} (h : i < (colsT t).length) : cntTo t (i + 1) = cntTo t i + if isCnt (colsT t)[i] then 1 else 0 := by
  unfold cntTo
  rw [List.take_succ_eq_append_getElem h, List.countP_append, List.countP_singleton]

theorem colsT_eq {t : Nat} (h : t < tablesRs.length) : colsT t = tablesRs[t].columns := by
  unfold colsT
  rw [List.getElem?_eq_getElem h]
  rfl

/-- The words of the frame while the names are read, and after. -/
abbrev midWs (tp : BitVec 64) (tc t : Nat) (s : TableShape) : List (Nat × Nat) :=
  [(120, t + 2), (144, aB (t + 1)), (192, rowV t s 1), (1728, aB (t + 1))] ++ rowW t s ++ [(112, (tp + BitVec.ofNat 64 (104 * (t + 1))).toNat), (160, rowV t s 0), (1280, aB (t + 1))] ++ [(336, aC t)] ++ loopW tp tc

theorem bytes_eq {d : DataMem} {p : BitVec 64} {bs : List UInt8} {n : Nat} (h : BytesAt d p bs) (hn : bs.length = n) : NativeRustcX64.bytesOf d p n = bs := by
  subst hn
  refine List.ext_getElem (by simp [NativeRustcX64.bytesOf]) fun i h1 h2 ↦ ?_
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [h i h2]
  rfl

theorem not_ult64 (x y : BitVec 64) : (!(CmpOp.ult.apply .W64 x y)) = true ↔ y.toNat ≤ x.toNat := by
  have : CmpOp.ult.apply .W64 x y = (BitVec.setWidth 64 x).ult (BitVec.setWidth 64 y) := rfl
  rw [this, BitVec.setWidth_eq, BitVec.setWidth_eq, Bool.not_eq_true', ← Bool.not_eq_true, BitVec.ult_iff_lt, BitVec.lt_def]
  omega

/-- The low bytes of `bcmp`'s answer as a number to add. -/
theorem more_eval [Kraken.Labels] {E : Env} {x c : BitVec 64} (h1 : (Sym.var 26).eval E = x) (h2 : (Sym.var 23).eval E = c) : more1.eval E = (if x.setWidth 32 = 0 then 1 else 0) + c := by
  have e : more1.eval E = BinOp.add.apply .W64 (BinOp.merge.apply .W8 0 (if CmpOp.eq.apply .W32 (BinOp.and.apply .W32 x x) 0 then 1 else 0)) c := by rw [← h1, ← h2]; rfl
  have hc : CmpOp.eq.apply .W32 (BinOp.and.apply .W32 x x) 0 = true ↔ x.setWidth 32 = 0 := by
    show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x &&& BitVec.setWidth 32 x)) == BitVec.setWidth 32 0) = true ↔ _
    rw [beq_iff_eq, BitVec.and_self, BitVec.setWidth_setWidth_of_le _ (by decide)]
    simp
  rw [e, bv_add64]
  congr 1
  by_cases hx : x.setWidth 32 = 0
  · rw [ite_eq_left hx, ite_eq_left (hc.mpr hx)]; rfl
  · rw [ite_eq_right hx, ite_eq_right (fun h ↦ hx (hc.mp h))]; rfl

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own0 Xs Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc t : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H


/-- A part of a held block is a region of a template. -/
theorem mid_seen {f : Nat} (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st.data) {p : BitVec 64} {u n z : Nat} (hb : (p, z) ∈ own) (hz : u + n ≤ z) (h0 : 0 < n) : Seen S m0 st.data.dmem (p + BitVec.ofNat 64 u, n) := by
  have hx := own_seen H h hb
  obtain ⟨w, i⟩ := inRange_part hx.noWrap hz h0
  exact ⟨h0, w, fun j hj ↦ by
    have := hx.map (u + j) (by simp only at hj ⊢; omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this, fun q hq ↦ hx.stack q (i q hq)⟩

/-- A region in a held block is off a GOT slot. -/
theorem got_off {f : Nat} (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st.data) {b r : BitVec 64 × Nat} (hb : b ∈ own) {l : Label} (hl : l ∈ runtimeSyms) (s1 : Seen S m0 st.data.dmem r) (s2 : Seen S m0 st.data.dmem (gotAddr l, 8))
    (hi : ∀ q, InRange r.1 r.2 q → InRange b.1 b.2 q) : Apart r.1 r.2 (gotAddr l) 8 :=
  ProverAsm.Runtime.Fragment.apart_of_disjoint s1.pos (by decide) s1.noWrap s2.noWrap fun q h1 h2 ↦ by
    obtain ⟨i, hi', rfl⟩ := ProverAsm.Commit.X64.InRange.exists h2
    exact h.run.1.2.2.2.1 b (h.own.live b hb) l hl i hi' (hi _ h1)

/-- **`bcmp` of a name's first three bytes with `cnt`.** -/
theorem Nw.cnt (hcmp : Spec (Kraken.label! "bcmp") (fun m ↦ BcmpPre Sr m ∧ CallRule m) fun m m' ↦ BcmpPost Sr m m' ∧ m'.df = false) (hSr : Sr + 2888 + 112 ≤ S) (N : Now 2944 Xs σ' own st) (hpc : st.pc = Kraken.label! "bcmp")
    (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf cntL, 3)]) (hc : BytesAt m0.dmem (addrOf cntL) [99, 110, 116]) {p : BitVec 64} {z : Nat} {bs : List UInt8} (hb : (p, z) ∈ own) (hz : 3 ≤ z) (hs : BytesAt st.data.dmem p bs) (h3 : 3 ≤ bs.length)
    (r1 : reg st.data .rdi = addrOf cntL) (r2 : reg st.data .rsi = p) (r3 : reg st.data .rdx = 3#64)
    (cont : ∀ st', Now 2936 Xs σ' own st' → After m0 rw s0 st "bcmp" [] own st' → ((reg st'.data .rax).setWidth 32 = 0 ↔ bs.take 3 = [99, 110, 116]) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h := N.kept
  have hin : (addrOf cntL, 3) ∈ [(addrOf cntL, 3)] := List.mem_singleton_self _
  have rc : ∀ q, InRange (addrOf cntL) 3 q → _ := fun q hq ↦ Ro.now H h ⟨_, hin, hq⟩
  have hp := own_live h hb
  have hl : ([99, 110, 116] : List UInt8).length = 3 := rfl
  have hB : BytesAt st.data.dmem (addrOf cntL) [99, 110, 116] := fun i hi ↦ (rc _ (inRange_lt' hi)).1.trans (hc i hi)
  have hT : BytesAt st.data.dmem p (bs.take 3) := fun i hi ↦ by
    rw [List.length_take] at hi
    rw [hs i (by omega), List.getElem_take]
  have l3 : (bs.take 3).length = 3 := by rw [List.length_take]; omega
  refine pure_step H (L := []) (V := fun _ ↦ False) (kp := own) hcmp hSr h hpc (fun hp' hc' ↦ ⟨?_, hc'⟩) N.reach (X := fun _ ↦ False) (fun _ hb ↦ hb) (fun m' hq ↦ ⟨hq.1.2.2, fun q hq' ↦ hq.1.2.1 q fun hx ↦ hq' (.inl hx), hq.2⟩) (fun q hq ↦ hq.elim)
    fun st' hq hk ha _ ↦ cont st' (N.after ha hk N.nd N.mem (fun b hb ↦ N.mem b (List.mem_append_right _ hb)) rfl) ha ?_
  · show StackOk st.data Sr ∧ Mapped st.data.dmem (reg st.data .rdi) (reg st.data .rdx).toNat ∧ Mapped st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat ∧ NoWrap (reg st.data .rdi) (reg st.data .rdx).toNat ∧ NoWrap (reg st.data .rsi) (reg st.data .rdx).toNat
    rw [r1, r2, r3]
    have w : p.toNat + z ≤ 2 ^ 64 := hp.2.1
    exact ⟨hp'.1, fun i hi ↦ (rc _ (inRange_lt' hi)).2.1, fun i hi ↦ hp.1 i (Nat.lt_of_lt_of_le hi hz), (Ro.off _ hin).1, show p.toNat + 3 ≤ 2 ^ 64 by omega⟩
  · have := hq.1.1
    rw [r1, r2, r3, show (3#64 : BitVec 64).toNat = 3 from rfl, bytes_eq hB hl, bytes_eq hT l3] at this
    exact this.trans eq_comm


/-- **The code at the name `i`** of table `t`, at directive 4064. -/
structure AtName (vP vQ vC : VecHdr) (nP nQ nZ : Nat) (tp : BitVec 64) (tc : Nat) (ss : List TableShape) (ht : t < ss.length) (σ' : RtState) (own : List (BitVec 64 × Nat)) (ws : List (Nat × Nat)) (i : Nat) (st : MachineState) : Prop where
  lp : Lp 2936 σ' own vP vQ vC nP nQ nZ tp tc ss t ws st
  rbx : reg st.data .rbx = BitVec.ofNat 64 (cntTo t i)
  rbp : reg st.data .rbp = ss[t].columns.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 16
  r12 : reg st.data .r12 = vP.ptr
  r13 : reg st.data .r13 = BitVec.ofNat 64 (aB (t + 1))
  r14 : reg st.data .r14 = BitVec.ofNat 64 i
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nS t)

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own0 Xs Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc t : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "AtN" => AtName (rt := rt) (S := S) (σ := σ) (T := T) (pool := pool) (wp := wp) (tb := tb) (cell := cell) (sc := sc) (blocks := blocks) (W := W) (m0 := m0) (lines' := lines') (own0 := own0) (d0 := d0) (s0 := s0) (t := t)

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

set_option maxHeartbeats 1600000 in
/-- **The name `i`**: to the next one, or to 4069 after the last. -/
theorem name_one (hpl : Placed peCode k) (hcmp : Spec (Kraken.label! "bcmp") (fun m ↦ BcmpPre Sr m ∧ CallRule m) fun m m' ↦ BcmpPost Sr m m' ∧ m'.df = false) (hSr : Sr + 2888 + 112 ≤ S) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf cntL, 3)])
    (hc : BytesAt m0.dmem (addrOf cntL) [99, 110, 116]) (ht : t < 6) (ht' : t < ss.length) {nP nQ nZ : Nat} (hb : ((ws.map (·.1)).all fun o ↦ Nat.ble (o + 8) 2888) = true)
    {i : Nat} (hi : i < nS t) (A : AtN vP vQ vC nP nQ nZ tp tc ss ht' σ' own ws i st) (hpc : st.pc = Host.addrOf (k + 4064))
    (next : ∀ st', AtN vP vQ vC nP nQ nZ tp tc ss ht' σ' own ws (i + 1) st' → st'.pc = Host.addrOf (k + if i + 1 = nS t then 4069 else 4064) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨c1, c2, c3, c4⟩ := cnt_all t ht
  have hx : t < tablesRs.length := by rw [tables_six]; exact ht
  have N := A.lp.now
  have hw0 : ∀ {st' : MachineState} (L : List (Nat × Nat)) (e : L = []), FrSame m0 L st.data.dmem st'.data.dmem → Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 2936 (loopXs vP vQ vC tp tc ss t) σ' own st' → OwnSame (loopXs vP vQ vC tp tc ss t ++ own0) st.data.dmem st'.data.dmem →
      Lp 2936 σ' own vP vQ vC nP nQ nZ tp tc ss t ws st' := fun L e hf hN hs ↦ by
    subst e
    refine A.lp.keep hN hf hs (fun _ h ↦ h) ?_
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨rfl, List.all_eq_true.mpr fun o ho ↦ by rw [Bool.and_eq_true]; exact ⟨rfl, List.all_eq_true.mp hb o ho⟩⟩
  obtain ⟨⟨hv, hl, hn⟩, -⟩ := A.lp.tabs t hx ht' (Nat.le_refl t)
  have hcol := colsT_eq hx
  have il : i < tablesRs[t].columns.length := by rw [← hcol]; omega
  have il' : i < ss[t].names.length := by omega
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := hn i il il'
  have hcap : tablesRs[t].columns.length ≤ ss[t].columns.cap := hv.2.2.2.1
  have mem : ∀ b ∈ ss[t].blocks, b ∈ own := fun b hb ↦ N.mem b (List.mem_append_left _ (by
    simp only [loopXs, List.mem_append, List.mem_cons]
    exact .inr (.inr (.inr (.inr (by rw [rest_cons ht']; exact List.mem_append_left _ hb))))))
  have mcol : (ss[t].columns.ptr, 24 * ss[t].columns.cap) ∈ own := mem _ (by
    unfold TableShape.blocks ProverAsm.Bus.X64.LayoutTables.Buf.block
    rw [ite_eq_right (by omega : ss[t].columns.cap ≠ 0)]
    simp)
  have sn := mid_seen H N.kept (u := 24 * i) (n := 24) mcol (by omega) (by omega)
  have sg := got_seen H N.kept (l := "bcmp") (by decide)
  have w1 := ProverAsm.Bus.X64.wordAt_of_usizeAt u2
  have w2 := word_ofNat (ProverAsm.Bus.X64.wordAt_of_usizeAt u3)
  have a16 : ss[t].columns.ptr + BitVec.ofNat 64 (24 * (i + 1)) + BitVec.ofNat 64 16 = ss[t].columns.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 40 := by
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have hlen : tablesRs[t].columns[i].toUTF8.toList.length = tablesRs[t].columns[i].utf8ByteSize := String.length_toList_toUTF8 _
  have hu : tablesRs[t].columns[i].utf8ByteSize < 2 ^ 64 := by omega
  have hcs := cnt_succ (t := t) (i := i) (by omega)
  have hlast : ∀ {E : Env} {b : Bool}, lastN.eval E = b → (Sym.var 22).eval E = BitVec.ofNat 64 (nS t) → (Sym.var 24).eval E = BitVec.ofNat 64 i → (b = true ↔ i + 1 = nS t) := fun {E b} h e1 e2 ↦ by
    have h' := isE_iff h
    rw [h', e1, show (ad (.var 24) (BusInputs.L 1)).eval E = (Sym.var 24).eval E + 1#64 from bv_add64 _ _, e2, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := congrArg BitVec.toNat h
    rw [ofNat_lt (by omega), ofNat_lt (by omega)] at this
    exact this.symm
  have size : ∀ {E : Env} {b : Bool}, long.eval E = b → (Sym.var 26).eval E = BitVec.ofNat 64 tablesRs[t].columns[i].utf8ByteSize → (b = true ↔ 3 ≤ tablesRs[t].columns[i].utf8ByteSize) := fun {E b} h e1 ↦ by
    have h' : (!(CmpOp.ult.apply .W64 ((Sym.var 26).eval E) 3#64)) = b := h
    rw [← h', e1, not_ult64, ofNat_lt hu]
    exact Iff.rfl
  have short : tablesRs[t].columns[i].utf8ByteSize < 3 → cntTo t (i + 1) = cntTo t i := fun h ↦ by
    rw [hcs, ite_eq_right, Nat.add_zero]
    intro hx
    have := congrArg List.length (beq_iff_eq.mp hx)
    simp only [hcol, List.length_take, hlen, List.length_cons, List.length_nil] at this
    omega
  refine go H hpl N.kept okName [0, 0, vP.ptr, BitVec.ofNat 64 (aB (t + 1)), BitVec.ofNat 64 (nS t), BitVec.ofNat 64 (cntTo t i), BitVec.ofNat 64 i, ss[t].names[i].ptr, BitVec.ofNat 64 tablesRs[t].columns[i].utf8ByteSize, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      ss[t].columns.ptr + BitVec.ofNat 64 (24 * i), gotAddr "bcmp"] 0 (by decide) rfl hpc (fun r hr ↦ ?_) ?_ (.inl rfl) N.reach ⟨A.r12, A.r13, A.r15, A.rbx, A.r14, A.rbp, trivial⟩ ⟨w1, w2, got_word H N.kept (by decide), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial, trivial, trivial⟩ (by decide)
    ⟨fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact sn
    · rw [List.mem_singleton.mp hr]; exact sg
  · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hr]
    exact got_off H N.kept mcol (by decide) sn sg fun q hq ↦ (inRange_part (own_live N.kept mcol).2.1 (show 24 * i + 24 ≤ _ by simp only; omega) (by omega)).2 q hq
  · -- `bcmp`
    obtain ⟨N1, o1⟩ := N.walk H G hk rfl rfl
    have f1 : FrSame m0 [] st.data.dmem st1.data.dmem := G.frame.mono rfl
    have hl3 := (size G.conds.1 rfl).mp rfl
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := G.regs
    have mnm : (ss[t].names[i].ptr, 1 * ss[t].names[i].cap) ∈ own := mem _ (by
      unfold TableShape.blocks
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ss[t].names[i], List.getElem_mem il', ?_⟩)))
      unfold ProverAsm.Bus.X64.LayoutTables.Buf.block
      rw [ite_eq_right (by omega : ss[t].names[i].cap ≠ 0)]
      exact List.mem_singleton_self _)
    have mX : (ss[t].names[i].ptr, 1 * ss[t].names[i].cap) ∈ rest ss t := by
      rw [rest_cons ht']
      unfold TableShape.blocks
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ss[t].names[i], List.getElem_mem il', ?_⟩))))
      unfold ProverAsm.Bus.X64.LayoutTables.Buf.block
      rw [ite_eq_right (by omega : ss[t].names[i].cap ≠ 0)]
      exact List.mem_singleton_self _
    have u7' : BytesAt st1.data.dmem ss[t].names[i].ptr tablesRs[t].columns[i].toUTF8.toList := fun j hj ↦ (o1 (ss[t].names[i].ptr, 1 * ss[t].names[i].cap) (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ mX))))) _ (inRange_lt' (by simp only; omega))).trans (u7 j hj)
    refine N1.cnt H hcmp hSr G.pc.1 Ro hc mnm (by omega) u7' (by omega) a5 a4 a1 fun st2 N2 A2 hx ↦ ?_
    have hf : FrSame m0 [] st.data.dmem st2.data.dmem := (f1.trans A2.frame).mono rfl
    have h2 := hw0 [] rfl hf N2 fun b hb q hq ↦ (A2.blocks b (N2.mem b hb) q hq).trans (o1 b hb q hq)
    refine go H hpl N2.kept okNamed [0, 0, vP.ptr, BitVec.ofNat 64 (aB (t + 1)), BitVec.ofNat 64 (nS t), BitVec.ofNat 64 (cntTo t i), BitVec.ofNat 64 i, ss[t].columns.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 16, reg st2.data .rax] 0 (by decide) rfl (A2.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil
      (.inl rfl) N2.reach ⟨(A2.regs .r12 rfl).trans a6, (A2.regs .r13 rfl).trans a7, (A2.regs .r15 rfl).trans a9, (A2.regs .rbx rfl).trans a2, (A2.regs .r14 rfl).trans a8, (A2.regs .rbp rfl).trans (a3.trans (by exact ptr_eval _ 1 16 rfl)), rfl, trivial⟩ trivial rfl trivial trivial trivial
      ⟨trivial, trivial, trivial⟩ (by decide) ⟨fun st3 G3 hk3 ↦ ?_, fun st3 G3 hk3 ↦ ?_, trivial⟩
    all_goals
      obtain ⟨N3, o3⟩ := N2.walk H G3 hk3 rfl rfl
      have f3 : FrSame m0 [] st.data.dmem st3.data.dmem := (hf.trans G3.frame).mono rfl
      have h3 := hw0 [] rfl f3 N3 fun b hb q hq ↦ (o3 b hb q hq).trans ((A2.blocks b (N2.mem b hb) q hq).trans (o1 b hb q hq))
      have hq := hlast G3.conds.1 rfl rfl
      obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := G3.regs
      have e1 : reg st3.data .rbx = BitVec.ofNat 64 (cntTo t (i + 1)) := by
        rw [b1, more_eval (x := reg st2.data .rax) (c := BitVec.ofNat 64 (cntTo t i)) rfl rfl, hcs]
        have hh : isCnt (colsT t)[i] = true ↔ (reg st2.data .rax).setWidth 32 = 0 := by
          rw [hx]
          unfold isCnt
          rw [beq_iff_eq]
          simp only [hcol]
        by_cases hz : (reg st2.data .rax).setWidth 32 = 0
        · rw [ite_eq_left hz, ite_eq_left (hh.mpr hz), BitVec.ofNat_add, BitVec.add_comm]; rfl
        · rw [ite_eq_right hz, ite_eq_right (fun h ↦ hz (hh.mp h)), Nat.add_zero]; exact BitVec.zero_add _
      have e2 : reg st3.data .rbp = ss[t].columns.ptr + BitVec.ofNat 64 (24 * (i + 1)) + BitVec.ofNat 64 16 := by
        rw [b2, a16]
        refine (bv_add64 _ _).trans ?_
        show BitVec.ofNat 64 24 + (ss[t].columns.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 16) = _
        rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      have e3 : reg st3.data .r14 = BitVec.ofNat 64 (i + 1) := b5.trans ((bv_add64 _ _).trans (BitVec.ofNat_add _ _).symm)
    · exact next st3 ⟨h3, e1, e2, b3, b4, e3, b6⟩ (by rw [ite_eq_left (hq.mp rfl)]; exact G3.pc)
    · exact next st3 ⟨h3, e1, e2, b3, b4, e3, b6⟩ (by rw [ite_eq_right (fun h ↦ Bool.false_ne_true (hq.mpr h))]; exact G3.pc)
  all_goals
    obtain ⟨N1, o1⟩ := N.walk H G hk rfl rfl
    have h1 := hw0 [] rfl (G.frame.mono rfl) N1 o1
    have hq := hlast G.conds.1 rfl rfl
    have hs : cntTo t (i + 1) = cntTo t i := short (Nat.not_le.mp fun h ↦ Bool.false_ne_true ((size G.conds.2.1 rfl).mpr h))
    obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := G.regs
    have e2 := (b2.trans (by exact ptr_eval _ 1 40 rfl)).trans a16.symm
    have e3 : reg st1.data .r14 = BitVec.ofNat 64 (i + 1) := b5.trans ((bv_add64 _ _).trans (BitVec.ofNat_add _ _).symm)
  · exact next st1 ⟨h1, by rw [hs]; exact b1, e2, b3, b4, e3, b6⟩ (by rw [ite_eq_left (hq.mp rfl)]; exact G.pc)
  · exact next st1 ⟨h1, by rw [hs]; exact b1, e2, b3, b4, e3, b6⟩ (by rw [ite_eq_right (fun h ↦ Bool.false_ne_true (hq.mpr h))]; exact G.pc)


/-- **The names from `i` on.** -/
theorem names_from (hpl : Placed peCode k) (hcmp : Spec (Kraken.label! "bcmp") (fun m ↦ BcmpPre Sr m ∧ CallRule m) fun m m' ↦ BcmpPost Sr m m' ∧ m'.df = false) (hSr : Sr + 2888 + 112 ≤ S) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf cntL, 3)])
    (hc : BytesAt m0.dmem (addrOf cntL) [99, 110, 116]) (ht : t < 6) (ht' : t < ss.length) {nP nQ nZ : Nat} (hb : ((ws.map (·.1)).all fun o ↦ Nat.ble (o + 8) 2888) = true)
    (cont : ∀ st', AtN vP vQ vC nP nQ nZ tp tc ss ht' σ' own ws (nS t) st' → st'.pc = Host.addrOf (k + 4069) → Eventually (step1 Host.exe) R st') :
    ∀ n i st, n + i + 1 = nS t → AtN vP vQ vC nP nQ nZ tp tc ss ht' σ' own ws i st → st.pc = Host.addrOf (k + 4064) → Eventually (step1 Host.exe) R st
  | 0, i, st, hi, A, hpc => name_one H hpl hcmp hSr Ro hc ht ht' hb (by omega) A hpc fun st' A' p' ↦ by
    have e : i + 1 = nS t := by omega
    rw [ite_eq_left e] at p'
    exact cont st' (e ▸ A') p'
  | n + 1, i, st, hi, A, hpc => name_one H hpl hcmp hSr Ro hc ht ht' hb (by omega) A hpc fun st' A' p' ↦ by
    rw [ite_eq_right (by omega)] at p'
    exact names_from hpl hcmp hSr Ro hc ht ht' hb cont n (i + 1) st' (by omega) A' p'

end

#guard_axioms Nw.cnt
#guard_axioms names_from

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
