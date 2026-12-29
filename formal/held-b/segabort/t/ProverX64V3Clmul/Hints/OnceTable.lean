module

public import ProverX64V3Clmul.Hints.Init.Out
public import ProverX64V3Clmul.Hints.Hide
public import ProverX64V3Clmul.Hints.TableLoad
public import ProverX64V3Clmul.Hints.TableCell
public import ProverX64V3Clmul.Runtime.Ghost.OnceCfg

/-!
# `TABLE`'s moves in a claim's ghost run (x86-64)

`table_once`: `TableRun (onceCfg (tableCellZ Z) F …) (cellView Z) S`, for the job's bytes `Z` that no claim may use but its own (`OnceCell.Z`). The claim sees `TABLE` as the cell of `onceCfg`: closed, or published by this claim or by another.

- `tableCell_ok`: what the claim's run takes of the cell, from `TABLE`'s place;
- `came`: another claim's table comes into the ghost memory (`Came`), as a state of the ghost runtime;
- `cell_load`: the atomic read of the word (`OnceStep.load`);
- `cell_call`: `Once::call` (`OnceStep.call`). This claim's closure runs with `TABLE`'s value among its bytes and the shared blocks `F` hidden (`RunCfg.hide`), so
  that no block of its run is frozen; or another claim has published.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **`TABLE` as a claim sees it**: the word is not complete; or the cell's value is published, its blocks off the runtime's GOT slots and the
job's bytes `Z` (`OnceCell.Z`). -/
def cellView [Kraken.Labels] (Z : BitVec 64 → Prop) : TableView where
  unseen d := Mapped d (addrOf tableLabel) tableBytes ∧ ¬ WordAt d tableCell.a 4 0
  seen h d := tableCell.Built (h.blocks babyTable) d ∧ (∀ b ∈ h.blocks babyTable, GotApart b.1 b.2) ∧ ∀ q, InWords (h.blocks babyTable) q → ¬ Z q
  new h := h.blocks babyTable

end

public section

private theorem in_at {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  have h : (a + BitVec.ofNat 64 i - a).toNat ≤ i := by
    rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by rw [BitVec.add_comm, BitVec.add_sub_cancel], BitVec.toNat_ofNat]
    exact Nat.mod_le _ _
  omega

private theorem at_off (a q : BitVec 64) : a + BitVec.ofNat 64 (q - a).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- No address is marked in the empty memory. -/
private theorem not_marked_empty {q : BitVec 64} : ¬ Marked ∅ q := by
  unfold Marked
  simp

section
variable [Kraken.Labels] {S : Nat} {tb : BitVec 64} {R W X : BitVec 64 → Prop} {m : MachineData} {σ σ' : RtState} {d : DataMem}

omit [Kraken.Labels] in
theorem markByte_perm {L L' : List (BitVec 64 × Nat)} (h : L'.Perm L) (q : BitVec 64) : markByte L' q = markByte L q := by
  have h1 : StartsAt L' = StartsAt L := funext fun p ↦ propext ⟨fun ⟨n, hn⟩ ↦ ⟨n, h.subset hn⟩, fun ⟨n, hn⟩ ↦ ⟨n, h.symm.subset hn⟩⟩
  have h2 : InWords L' = InWords L := funext fun p ↦ propext ⟨InWords.perm h, InWords.perm h.symm⟩
  unfold markByte
  rw [h1, h2]

/-- **The ghost runtime sees of a state its bytes, its blocks in any order, and its threads.** -/
theorem ginv_ext (h : GInv S tb R W X m σ d) (ho : ∀ q, σ'.own q ↔ σ.own q) (hp : σ'.live.Perm σ.live) (ht : ∀ i, σ'.tls i = σ.tls i) (hr : ∀ i, σ'.thr i = σ.thr i) :
    GInv S tb R W X m σ' d where
  own q := by rw [ho, h.own q]; exact and_congr_right fun _ ↦ not_congr ⟨InWords.perm hp.symm, InWords.perm hp⟩
  hole q hq := (ho q).mpr (h.hole q hq)
  base q hq hw := h.base q hq (InWords.perm hp hw)
  marks q hq := by rw [markByte_perm hp]; exact h.marks q hq
  full q hq := h.full q ((ho q).mp hq)
  tls i := (ht i).trans (h.tls i)
  thr i := (hr i).trans (h.thr i)
  small b hb := h.small b (hp.mem_iff.mp hb)

/-- A byte that is not the ghost runtime's is the claim's base, or in a live block. -/
theorem _root_.ProverAsm.Runtime.GInv.base_or (h : GInv S tb R W X m σ d) {q : BitVec 64} (hq : ¬ σ.own q) : GBase S R W X m q ∨ InWords σ.live q := by
  by_cases hb : GBase S R W X m q
  · exact .inl hb
  · exact .inr (Classical.byContradiction fun hw ↦ hq ((h.own q).mpr ⟨hb, hw⟩))

end

section
variable [Kraken.Labels] {S : Nat} {tb : BitVec 64} {R W Z : BitVec 64 → Prop} {m : MachineData} {σ : RtState} {d d' : DataMem}

local notation "TC" => tableCellZ Z

theorem tableCell_mem {hs : List Region} {q : BitVec 64} {h : GPowHdr} (hh : hs = h.blocks babyTable) (hq : (tableCellZ Z).Val hs q) : TableMem (some h) q := by
  rcases hq with hq | hq | hq
  · exact .inl (tableCell_all.mp (.inl hq))
  · exact .inl (tableCell_all.mp (.inr hq))
  · exact .inr ⟨h, rfl, hh ▸ hq⟩

/-- **What a claim's run takes of `TABLE`**: its bytes are off the claim's own and off the hole. -/
theorem tableCell_ok (hoff : ∀ q, AllocRd S R W m [] q → ¬ InRange (addrOf tableLabel) tableBytes q) (hh : ∀ q, InRange (addrOf tableLabel) tableBytes q → ¬ InHole q) :
    (tableCellZ Z).Ok S R W m where
  off q h hA := hoff q h (tableCell_all.mp hA)
  hole q hA := hh q (tableCell_all.mp hA)
  word := tableCell_word
  read := tableCell_read
  blocks _ := fun ⟨_, _, ⟨hd, _⟩, hb⟩ ↦ ⟨(List.pairwise_cons.mp hd.2).2, fun b hb' ↦
    ⟨hd.1 b (List.mem_cons_of_mem _ hb'), (hb b hb').1, (hb b hb').2.2.1, (hb b hb').2.1, (hb b hb').2.2.2⟩⟩
  apart _ := fun ⟨_, _, ⟨hd, _⟩, _⟩ _ ⟨b, hb, hq⟩ hA ↦
    not_both_of_apart ((List.pairwise_cons.mp hd.2).1 b hb) (hd.1 _ List.mem_cons_self) (hd.1 b (List.mem_cons_of_mem _ hb)) (tableCell_all.mp hA) hq

/-- **Another claim's table comes** into the ghost memory. -/
theorem came {Y : BitVec 64 → Prop} {hs : List Region} (hi : GInv S tb R W (tableCellZ Z).B m σ d) (hl : LiveApart σ d) (hg : GotSlots σ d) (hp : TabPlace σ)
    (hY : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ Y (gotAddr l + BitVec.ofNat 64 i)) (hC : Came TC S tb R W m Y d d' hs) :
    ∃ σ' h, hs = h.blocks babyTable ∧ GInv S tb R W (tableCellZ Z).B m σ' d' ∧ LiveApart σ' d' ∧ GotSlots σ' d' ∧ σ'.live = σ.live ++ hs ∧ (∀ q, σ'.own q → σ.own q) ∧
      SameThreads σ σ' ∧ TabSeen (cellView Z) σ' d' h ∧ ∀ q, InRegions hs q → σ.own q := by
  obtain ⟨σ1, σ2, h1, l1, h2, l2, e⟩ := hC.live
  have hp2 : (σ.live ++ hs).Perm σ2.live := by rw [e]; exact (h1.live_perm hi l1 hl).symm.append_right hs
  have h' : GInv S tb R W (tableCellZ Z).B m { σ with own := σ2.own, live := σ.live ++ hs } d' :=
    ginv_ext h2 (fun _ ↦ .rfl) hp2 (fun i ↦ (hi.tls i).trans (h2.tls i).symm) fun i ↦ (hi.thr i).trans (h2.thr i).symm
  have l0 := l2.perm hp2
  have l' : LiveApart { σ with own := σ2.own, live := σ.live ++ hs } d' := ⟨l0.1, l0.2.1, l0.2.2⟩
  have hown : ∀ q, σ2.own q → σ.own q := fun q hq ↦ by
    obtain ⟨h3, h4⟩ := (h'.own q).mp hq
    exact (hi.own q).mpr ⟨h3, fun ⟨b, hb, hq'⟩ ↦ h4 ⟨b, List.mem_append_left _ hb, hq'⟩⟩
  obtain ⟨hh, hm, hnw, -, -, hw, hgp, hgi, hbl, hdj, hco⟩ := tableCell_table (σ := { σ with own := σ2.own, live := σ.live ++ hs }) hC.built l'
    (fun b hb ↦ List.mem_append_right _ hb) (fun i _ ↦ hC.full _) hp.1 (fun q hq ho ↦ hp.2.1 q hq (hown q ho)) hp.2.2
  have hpw := List.pairwise_append.mp l'.2.1
  refine ⟨_, _, hh, h', l', ⟨fun l hls ↦ ?_, fun b hb ↦ ?_, hg.2.2⟩, rfl, hown, ⟨rfl, rfl⟩,
    ⟨⟨hh ▸ hC.built, fun b hb ↦ hC.got b (hh ▸ hb), fun q hq hz ↦ h'.base q (.inr (.inr (.inr hz))) (inWords_append.mpr (.inr (hh ▸ hq)))⟩, hm, hw, hgp, hgi, fun b hb ↦ ⟨(hbl b hb).2.1, (hbl b hb).2.2, l'.1 b (hbl b hb).1⟩, hdj, hco⟩, fun q hq ↦ ?_⟩
  · obtain ⟨g1, g2, g3⟩ := hg.1 l hls
    refine ⟨LocalJob.wordAt_congr g1 fun i hi' ↦ hC.same _ (fun h ↦ g3 i hi' (hi.hole _ h)) (fun h ↦ ?_) (hY l hls i hi'), g2, fun i hi' h ↦ g3 i hi' (hown _ h)⟩
    rcases tableCell_mem hh h with h | ⟨_, hg', b, hb, h⟩
    · exact hp.2.2 l hls i hi' h
    · cases hg'; exact hC.got b (hh ▸ hb) l hls i hi' h
  · exact (List.mem_append.mp hb).elim (hg.2.1 b) (hC.got b)
  · obtain ⟨b, hb, hq⟩ := hq
    refine (hi.own q).mpr ⟨fun h ↦ h'.base q h ⟨b, List.mem_append_right _ hb, hq⟩, fun ⟨b', hb', hq'⟩ ↦ ?_⟩
    exact not_both_of_apart (hpw.2.2 b' hb' b hb) (l'.2.2 b' (List.mem_append_left _ hb')).2.1 (l'.2.2 b (List.mem_append_right _ hb)).2.1 hq' hq

omit [Kraken.Labels] in
/-- Blocks at the live list's end are a call's new ones. -/
theorem liveSwap_append {σ σ' : RtState} {hs : List Region} (h : σ'.live = σ.live ++ hs) : LiveSwap σ σ' [] hs := fun b ↦ by simp [h]

theorem hole_some (hi : GInv S tb R W (tableCellZ Z).B m σ d) {q : BitVec 64} (hq : InHole q) : ¬ (d.get? q).isNone := by rw [hi.marks q hq]; simp

end

section
variable [Host] {F : List Region} {rt : Runtime} {S0 S : Nat} {tb : BitVec 64} {R W Z : BitVec 64 → Prop} {m0 : MachineData}

local notation "TC" => tableCellZ Z

local notation "CC" => onceCfg (tableCellZ Z) F rt S0 tb R W m0

/-- **The atomic read of the word**: not complete; or the table is published, and it comes into the ghost memory. -/
theorem cell_load {n : Nat} {σ : RtState} {st : MachineState} {Q : MachineState → Prop} (hk : wordLoad.IsInfixAt Host.prog n) (hpc : st.pc = Host.addrOf n)
    (hrt : RtAt (CC).rt σ st.data.dmem) (htab : TabAt (cellView Z) σ st.data.dmem none)
    (k1 : ∀ st' v, v = 3 ∨ v = 1 ∨ v = 5 → WordOut n v st st' → st'.data.dmem = st.data.dmem → Q st')
    (k2 : ∀ st' σ' h, WordOut n 0 st st' → TabCame (cellView Z) (CC).rt σ σ' st.data.dmem st'.data.dmem h → Q st') : Eventually (CC).tr Q st := by
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = Host.addrOf n := hpc
  obtain ⟨hp, hmap, hcl⟩ := htab
  obtain ⟨hi, hl, hg⟩ := hrt
  have hnw := tableCell_noWrap hp.1
  have hw : WordAt m.dmem (tableCellZ Z).a 4 (wordOf m.dmem (tableCellZ Z).a 4) := ⟨fun i hi ↦ hmap.isSome_of_inRange (tableCell_all.mp (.inl (in_at hi))), rfl⟩
  refine .step _ Q (.load hcl (word_load hk hw hnw).1 fun dv _ hfull ↦ ?_) fun _ h ↦ .done _ h
  refine step1Acc_iff.mpr (allIn_mono (fun q h ↦ .inr h) (fun _ h ↦ h.elim) (fun s hs ↦ ?_) _
    (step1Acc_iff.mp (word_load hk (m := { m with dmem := dv }) (v := wordOf dv (tableCellZ Z).a 4) ⟨fun i _ ↦ hfull _, rfl⟩ hnw).2))
  obtain ⟨hW, hd⟩ := hs
  refine ⟨hd, fun v hv hv' ↦ k1 _ v hv ⟨hW.pc, by rw [← hv'.2]; exact hW.rax, hW.regs, hW.df⟩ rfl, fun h0 hs d' hC ↦ ?_⟩
  obtain ⟨σ', h, hh, hi', hl', hg', hlv, hown, hth, hseen, hfr⟩ := came hi hl hg hp (fun _ _ _ _ h ↦ h) hC
  refine k2 _ σ' h ⟨hW.pc, by rw [← h0.2]; exact hW.rax, hW.regs, hW.df⟩ ⟨hseen, ⟨hi', hl', hg'⟩, by rw [show (cellView Z).new h = hs from hh.symm]; exact liveSwap_append hlv, hown, hth, fun q _ ↦ hC.full q,
    fun q hq ↦ hC.same q (fun h ↦ hq (.inr (hi.hole q h))) (fun h ↦ hq (.inl (tableCell_mem hh h))) id, fun q hq ↦ .inl (hfr q (hh ▸ hq)),
    fun q hq hn ↦ absurd hn (hole_some hi hq)⟩

/-- A byte that the claim has in each memory is of its base: none of its blocks. -/
theorem cell_mine {q : BitVec 64} (h : (CC).Mine q) : W q ∨ scratchRet m0 S0 q :=
  (h ∅).2.2.imp_right fun h ↦ h.elim id fun h ↦ absurd h.1 not_marked_empty

/-- A byte that the claim reads in each memory, not of the shared blocks, is of its base. -/
theorem cell_reads {q : BitVec 64} (h : ∀ d, (CC).Rd d q) (hF : ¬ InWords F q) : AllocRd S0 R W m0 [] q := by
  rcases h ∅ with (h | h) | h | h
  · exact h
  · exact absurd h not_marked_empty
  · exact absurd h hF
  · have := h.1.1 0 (by decide)
    simp at this

/-- The base with the cell's value among the claim's bytes, and the word held. -/
theorem base_run {q : BitVec 64} : GBase S0 (fun q ↦ R q ∨ (tableCellZ Z).V q) (fun q ↦ W q ∨ (tableCellZ Z).V q) (fun q ↦ InRange (tableCellZ Z).a 4 q ∨ (tableCellZ Z).Z q) m0 q ↔ GBase S0 R W (tableCellZ Z).B m0 q := by
  simp only [GBase, AllocRd, OnceCell.B, OnceCell.A]
  generalize (tableCellZ Z).V q = v, InRange (tableCellZ Z).a 4 q = w, (tableCellZ Z).Z q = z
  tauto

/-- A call's effect, from a state with the same bytes and threads. -/
private theorem rtPost_from {rt : Runtime} {n : Nat} {σ0 σ σ' : RtState} {G : BitVec 64 → Prop} {m m' : MachineData} (h : RtPost rt n σ0 σ' G m m')
    (ho : ∀ q, σ0.own q ↔ σ.own q) (ht : SameThreads σ σ0) : RtPost rt n σ σ' G m m' := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨⟨h1, fun q hq ↦ h2 q fun h ↦ hq (h.imp_left (ho q).mp)⟩, h3, h4, fun q hq ↦ h5 q fun h ↦ hq (h.imp_left (ho q).mp), fun q hq ↦ (h6 q hq).imp_left (ho q).mp, h7,
    ⟨h8.1.trans ht.1, h8.2.trans ht.2⟩⟩

/-- **`Once::call` with `TABLE`'s closure**, the word not complete: this claim builds the table, or another has. -/
theorem cell_call (hh : ∀ q, GBase S0 R W (tableCellZ Z).B m0 q → ¬ InHole q) (hF : ∀ q, ConstByte q → ¬ InWords F q) (hS : rt.budget ≤ S)
    (hcl : ∀ C' : RunCfg, C'.OkW → C'.rt.budget = rt.budget → ClosureIn C' S) {σ : RtState} {m : MachineData} (H : OnceSite (CC) (cellView Z) S σ m)
    (hstk : (CC).OnStk (onceStack S) m) : Eventually (CC).tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ∃ σ' h, OnceOut (CC) (cellView Z) S σ σ' h m st.data) ∨ AllocAbort st) ⟨m, Kraken.label! onceCallLabel⟩ := by
  obtain ⟨hp, hTmap, hw3⟩ := H.tab
  obtain ⟨hst, hi, hl, hsn, hg, hgo⟩ := H.rt
  have hi : GInv S0 tb R W (tableCellZ Z).B m0 σ m.dmem := hi
  refine .step _ _ ?_ fun _ h ↦ .done _ h
  by_cases hM : ∃ md, ModeOk TC F S0 tb R W m0 md m.dmem
  swap
  · exact .never fun md h ↦ hM ⟨md, h⟩
  -- The shared blocks are live.
  obtain ⟨bs, hbs⟩ : ∃ bs, σ.live.Perm (F ++ bs) := by
    obtain ⟨md, hM⟩ := hM
    obtain ⟨σ1, h1, g1, bs, hb⟩ := hM.live
    have hmd := hM.mode
    cases md with
    | seen hs => exact absurd hmd.1 hw3
    | run o => exact nomatch hM.open_
    | closed => exact ⟨bs, (hi.live_perm' h1 (.of_live hl) g1).trans (hb.trans List.perm_append_comm)⟩
  have hFl : ∀ q, InWords F q → InWords σ.live q := fun q ⟨b, hb, hq⟩ ↦ ⟨b, hbs.symm.subset (List.mem_append_left _ hb), hq⟩
  obtain ⟨r0, t, hr0, ht, hTnw', hT, htop, hTap, hZ, -⟩ := H.geo
  have hN : onceStack S = S + closureFrame + 112 := rfl
  have hstkN : (rspOf m - BitVec.ofNat 64 (onceStack S)).toNat = r0 - onceStack S := by rw [← hr0]; exact KeccakGkr.toNat_sub_of_le (by rw [hr0]; exact hT)
  have hsr : ∀ p, scratchRet m (onceStack S) p ↔ r0 - onceStack S ≤ p.toNat ∧ p.toNat < r0 + 8 := fun p ↦ by
    rw [scratchRet_iff (by omega) (by omega), hr0]
  have hbase : ∀ {q}, scratchRet m (onceStack S) q → GBase S0 R W (tableCellZ Z).B m0 q := fun hq ↦ .inl (.inr (.inr (.inl (hstk _ hq))))
  have honceR : ∀ p, onceFrameAt m p → scratchRet m (onceStack S) p := fun p hp ↦ by
    unfold onceFrameAt at hp
    rw [inRange_num (KeccakGkr.toNat_sub_of_le (by simp only [onceFrame]; omega)) (by simp only [onceFrame]; omega)] at hp
    simp only [onceFrame] at hp
    rw [hsr]; omega
  have hscR : ∀ p, scratch m (onceStack S) p → scratchRet m (onceStack S) p := fun p h ↦ Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  have hVT : ∀ {q}, (tableCellZ Z).V q → InRange (addrOf tableLabel) tableBytes q := fun h ↦ tableCell_all.mp (.inr h)
  have hTA : ∀ {q}, InRange (addrOf tableLabel) tableBytes q → GBase S0 R W (tableCellZ Z).B m0 q := fun h ↦ .inr (.inr (.inl (tableCell_all.mpr h)))
  have hslot : ∀ q, InRange (rspOf m + 32#64) 8 q → InRange (rspOf m) 56 q := fun q hq ↦ by
    have e32 : (rspOf m + 32#64).toNat = r0 + 32 := by
      show (rspOf m + BitVec.ofNat 64 32).toNat = _
      rw [toNat_add_of_lt (by omega), hr0]
    rw [inRange_num e32 (by omega)] at hq
    rw [inRange_num hr0 htop]; omega
  refine .call hw3 (S' := S + closureFrame) (f := Kraken.label! tableClosureLabel) ⟨rfl, Nat.le_trans hS (Nat.le_add_right _ _), hst, fun q hq ↦ hstk q hq, H.df, H.align, H.rdi,
    by rw [H.rdx]; exact H.vt.1, by rw [H.rdx]; exact H.vt.2, fun q hq ↦ ?_⟩ ?_ ?_
  · -- The vtable's word.
    rw [H.rdx] at hq
    refine ⟨(H.rd q (.inr hq) m.dmem).elim id fun h ↦ h.elim (fun h ↦ .inr (hi.marked.mpr (hFl q h))) fun h ↦ absurd h.1 hw3, fun hs ↦ ?_⟩
    obtain ⟨hnw, hap, -⟩ := H.vtOff
    unfold Apart at hap; unfold NoWrap at hnw
    rw [hstkN] at hap
    rw [inRange_num rfl hnw] at hq
    rw [show scratchRet m (S + closureFrame + onceFrame) q ↔ _ from hsr q] at hs
    omega
  · -- This claim runs the closure.
    rintro ⟨m1, pc1⟩ B
    obtain rfl : pc1 = Kraken.label! tableClosureLabel := B.pc
    obtain ⟨j, hj, hrsp1⟩ : ∃ j, j ≤ onceFrame ∧ rspOf m1 = rspOf m - BitVec.ofNat 64 j := B.rsp
    have hj' : j ≤ 112 := hj
    have hr1 : (rspOf m1).toNat = r0 - j := by rw [hrsp1, KeccakGkr.toNat_sub_of_le (by omega), hr0]
    have hs1 : ∀ q, scratchRet m1 (S + closureFrame) q → scratchRet m (onceStack S) q := fun q hq ↦ by
      rw [scratchRet_iff (by rw [hr1]; exact Init.num_le (by omega) hj') (by omega), hr1] at hq
      rw [hsr, hN]
      exact ⟨Nat.le_trans (Init.num_low hj') hq.1, Nat.lt_of_lt_of_le hq.2 (Nat.add_le_add_right (Nat.sub_le _ _) _)⟩
    have hmem : ∀ q, ¬ onceFrameAt m q → ¬ InRange (addrOf tableLabel) tableBytes q → m1.dmem.get? q = m.dmem.get? q := fun q h1 h2 ↦ B.mem q h1 fun h ↦ h2 (hVT h)
    have hk21 : Kept m.dmem m1.dmem := fun q _ ↦ B.full q
    have hi1 : GInv S0 tb R W (tableCellZ Z).B m0 σ m1.dmem := (CC).rt.inv_frame σ _ _ hi fun q hq ↦
      hmem q (fun h ↦ ((hi.own q).mp hq).1 (hbase (honceR q h))) fun h ↦ ((hi.own q).mp hq).1 (hTA h)
    have hl1 : LiveApart σ m1.dmem := LiveApart.of_kept hl hk21
    have hg1 : GotSlots σ m1.dmem := GotSlots.of_sameOutside hg (W := fun q ↦ onceFrameAt m q ∨ InRange (addrOf tableLabel) tableBytes q)
      (fun q hq ↦ hmem q (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr h)) fun l hls i hi' h ↦ h.elim (fun h ↦ hgo l hls i hi' (honceR _ h)) (hp.2.2 l hls i hi')
    -- The closure's run, the shared blocks hidden.
    set C1 := claimCfgX rt S0 tb (fun q ↦ R q ∨ (tableCellZ Z).V q) (fun q ↦ W q ∨ (tableCellZ Z).V q) (fun q ↦ InRange (tableCellZ Z).a 4 q ∨ (tableCellZ Z).Z q) F m0 with hC1
    have e1 : C1.rt = (CC).rt := by
      have h : GInv S0 tb (fun q ↦ R q ∨ (tableCellZ Z).V q) (fun q ↦ W q ∨ (tableCellZ Z).V q) (fun q ↦ InRange (tableCellZ Z).a 4 q ∨ (tableCellZ Z).Z q) m0 = GInv S0 tb R W (tableCellZ Z).B m0 :=
        funext fun σ ↦ funext fun d ↦ propext ⟨GInv.congr fun _ ↦ base_run, GInv.congr fun _ ↦ base_run.symm⟩
      show ghostRt _ _ _ _ _ _ _ = ghostRt _ _ _ _ _ _ _
      simp only [ghostRt, h]
    have hpF := List.pairwise_append.mp ((hbs.pairwise_iff fun h ↦ apart_symm h).mp hl1.2.1)
    have hHide : HideOk (CC).rt F m1.dmem :=
      { ext := fun _ _ _ h ho hp ht hr _ ↦ ginv_ext h ho hp (fun i ↦ congrFun ht i) fun i ↦ congrFun hr i
        live := fun b hb ↦ hl1.2.2 b (hbs.symm.subset (List.mem_append_left _ hb))
        apart := hpF.1
        got := fun b hb ↦ hg.2.1 b (hbs.symm.subset (List.mem_append_left _ hb)) }
    have hC1ok : (C1.hide F m1.dmem).OkW := RunCfg.hide_ok (claim_ok fun q hq ↦ hh q (base_run.mp hq)) (e1 ▸ hHide) fun _ _ h ↦ h
    have hpre0 : RtPre (hideRt C1.rt F m1.dmem) (S + closureFrame) (σ.down F bs) m1 := by
      rw [e1]
      exact hHide.down_pre hbs (fun q hq h ↦ hi.base q (hbase (hs1 q hq)) (hFl q h)) ⟨B.stack, hi1, hl1, fun q hq ↦ hsn q (hs1 q hq), hg1, fun l hls i hi' h ↦ hgo l hls i hi' (hs1 _ h)⟩
    -- The caller's bytes are of the claim's base.
    have hmine : ∀ q, (CC).Mine q → GBase S0 R W (tableCellZ Z).B m0 q := fun q h ↦ .inl ((cell_mine h).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h)))
    have hown : ∀ q, Init.SiteByte m q → ¬ (σ.down F bs).own q := fun q hq h ↦ h.elim (H.byte hq) fun h ↦ by
      rcases hq with hq | hq | hq
      · exact hF q hq h
      · refine hi.base q ?_ (hFl q h)
        by_cases hlt : q.toNat < r0
        · exact hbase ((hsr q).2 (by omega))
        · exact hmine q (H.frame q ((inRange_num hr0 htop).2 (by omega))).2.2
      · exact hi.base q (hTA hq) (hFl q h)
    have hrd1 : ∀ {q}, (CC).Mine q → ∀ d, C1.Rd d q := fun h d ↦ .inl ((cell_mine h).elim (fun h ↦ .inr (.inl (.inl h))) fun h ↦ .inr (.inr (.inl h)))
    have hcpre := H.closure_pre hj hrsp1 B.align B.rdi B.df (fun i _ ↦ B.full _) hmem hpre0 hown
    refine (hcl _ hC1ok rfl H.off.linked (σ.down F bs) (rspOf m + 32#64) m1 ⟨hcpre, fun q hq d ↦ ?_, fun q hq d ↦ ?_, fun q hq d ↦ ?_⟩
      fun q hq ↦ hstk q (hs1 q hq)).monoR fun st2 h2 ↦ ?_
    · rcases hq with hq | hq
      · have hm := (H.frame q (hslot q hq)).2.2
        exact ⟨hrd1 hm d, (hm d).2.1, (cell_mine hm).imp .inl .inl⟩
      · have hin : InRange (addrOf tableLabel) tableBytes q := by unfold InRange at hq ⊢; simp only [giantOff, tableBytes] at hq ⊢; omega
        have hV : (tableCellZ Z).V q := by
          simp only [tableCell]
          exact .inl hq
        exact ⟨.inl (.inl (.inr hV)), hh q (hTA hin), .inl (.inr hV)⟩
    · rw [show reg m1 .rdi = reg m .rsi from B.rdi, H.rsi] at hq
      refine hrd1 (H.frame q ?_).2.2 d
      have e24 : (rspOf m + 24#64).toNat = r0 + 24 := by
        show (rspOf m + BitVec.ofNat 64 24).toNat = _
        rw [toNat_add_of_lt (by omega), hr0]
      rw [inRange_num e24 (by omega)] at hq
      rw [inRange_num hr0 htop]; omega
    · exact .inl ((cell_reads (H.rd q (.inl hq)) (hF q hq)).imp .inl (Or.imp_left .inl))
    rcases h2 with ⟨hpc2, hrsp2, hdf2, σ2, g, hpost, -, hbuilt, hnoSlot, hnoT, hswap, hhand, -⟩ | h2
    swap
    · exact .inl ⟨h2.1, h2.2, .inr h2⟩
    rw [show (C1.hide F m1.dmem).rt = hideRt C1.rt F m1.dmem from rfl, e1] at hpost
    -- The state that the closure's stands for.
    have hU := rtPost_from (σ := σ) (hHide.unpost (fun _ _ ↦ rfl) hpost) (fun q ↦ ⟨fun h ↦ h.1.resolve_right h.2, fun h ↦ ⟨.inl h, fun h' ↦
      ((hi.own q).mp h).2 (hFl q h')⟩⟩) ⟨rfl, rfl⟩
    have hi2 : GInv S0 tb R W (tableCellZ Z).B m0 (σ2.up F) st2.data.dmem := hU.2.1
    have e := hdrOf_eq hbuilt.1
    have hlive : ∀ b ∈ g.blocks babyTable, b ∈ σ2.live := fun b hb ↦ (hbuilt.2.2.1 b hb).1
    refine .inr ⟨g.blocks babyTable, ⟨hpc2, hrsp2, hpost.1.1, hdf2, fun q hq ↦ H.closure_frame hj hrsp1 hown (fun p _ ↦ B.full p) hpost q (.inl hq),
      congrArg (GPowHdr.blocks · babyTable) e, ?_, fun σ3 h3 l3 b hb ↦ ⟨?_, hHide.notMem hpost.2.1 hpost.2.2.1 (hlive b hb)⟩⟩, fun g3 P ↦ .inl ⟨P.pc, P.rsp, σ2.up F, g, ?_⟩⟩
    · show GPowAt _ _ (hdrOf _ _) _ ∧ _
      rw [e]
      exact ⟨hbuilt.1, hbuilt.2.1, hbuilt.2.2.2, fun b hb ↦ have h := (hpost.2.2.1.2.2 b (hlive b hb)).2.2;
        ⟨h.1, h.2.2.1, hi2.small b (List.mem_append_right _ (hlive b hb)), h.2.2.2⟩⟩
    · exact (hi2.live_perm h3 hU.2.2.1 l3).subset (List.mem_append_right _ (hlive b hb))
    · refine H.out hTmap hj hrsp1 hk21 (fun q hq ↦ hmem q (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr h)) ⟨hi1, hl1, hg1⟩ hU
        ⟨hbuilt.1, hbuilt.2.1, fun b hb ↦ ⟨List.mem_append_right _ (hlive b hb), (hbuilt.2.2.1 b hb).2⟩, hbuilt.2.2.2⟩ (fun q hq h ↦ hnoSlot q hq h.1) (fun q hq h ↦ hnoT q hq h.1)
        (fun b ↦ ?_) (fun b hb ↦ ?_) (fun _ h ↦ h) P.regs P.df (fun q _ ↦ P.full q) P.built.1 (fun q hq ↦ P.same q (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr h))
        (fun q hq hn ↦ absurd hn (hole_some hi hq)) ⟨P.built, fun b hb ↦ hpost.2.2.2.2.2.1.2.1 b (hlive b hb), fun q ⟨b, hb, hq⟩ hz ↦
          hi2.base q (.inr (.inr (.inr hz))) ⟨b, List.mem_append_right _ (hlive b hb), hq⟩⟩
      · have h1 : b ∈ σ.live ↔ b ∈ F ∨ b ∈ bs := by rw [hbs.mem_iff, List.mem_append]
        have h2 : b ∈ σ2.live ↔ b ∈ bs ∨ b ∈ g.blocks babyTable := by simpa [RtState.down] using hswap b
        show b ∈ F ++ σ2.live ↔ (b ∈ σ.live ∧ b ∉ []) ∨ b ∈ g.blocks babyTable
        simp only [List.mem_append, h1, h2, List.not_mem_nil, not_false_eq_true, and_true]
        exact or_assoc.symm
      · obtain ⟨h1, h2, h3⟩ := hhand b hb
        refine ⟨h1, h2, fun i hi' ↦ ⟨(h3 i hi').1.imp_left fun h ↦ h.resolve_right ?_, fun h ↦ (h3 i hi').2.1 h.1, (h3 i hi').2.2⟩⟩
        exact hHide.off hpost.2.1 hpost.2.2.1 (hlive b hb) (in_at hi')
  · -- Another claim has published the table.
    intro hs g3 D
    obtain ⟨σ', h, hh', hi', hl', hg', hlv, hown', hth, hseen, hfr⟩ := came hi hl hg hp (fun l hls i hi' h ↦ hgo l hls i hi' (hscR _ h)) D.came
    have hnh : ∀ {q}, ¬ σ.own q → ¬ InHole q := fun h h' ↦ h (hi.hole _ h')
    refine .inl ⟨D.pc, D.rsp, σ', h, D.df, ⟨⟨D.regs, fun q _ _ ↦ D.came.full q⟩, hi', hl', fun q hq ↦ D.came.same q (fun h ↦ hq (.inl (hi.hole q h)))
      (fun h ↦ hq (.inr (.inr (.inl (.inr (tableCell_mem hh' h)))))) fun h ↦ hq (.inr (.inl h)), fun q hq ↦ .inl (hown' q hq), hg', hth⟩, fun q hq ho ↦ ?_,
      ⟨⟨hp.1, fun q hq ho ↦ hp.2.1 q hq (hown' q ho), hp.2.2⟩, hseen⟩, fun q hq ↦ .inl (hfr q (hh' ▸ hq)), by rw [show (cellView Z).new h = hs from hh'.symm]; exact liveSwap_append hlv, fun b hb ↦ ?_,
      fun q hq hn ↦ absurd hn (hole_some hi hq)⟩
    · obtain ⟨r, hr, hq⟩ := hq
      rw [List.mem_singleton] at hr; subst hr
      exact (H.frame q (hslot q hq)).1 (hown' q ho)
    · have hb' : b ∈ σ'.live := by rw [hlv, hh']; exact List.mem_append_right _ hb
      refine ⟨fun i _ ↦ D.came.full _, (hl'.2.2 b hb').2.1, fun i hi1 ↦ ⟨.inl (hfr _ (hh' ▸ ⟨b, hb, in_at hi1⟩)), hl'.1 b hb' i hi1, fun h ↦ ?_⟩⟩
      exact hi'.base _ (hbase h) ⟨b, hb', in_at hi1⟩

/-- **The moves at `TABLE`'s `Once` word in a claim's ghost run.** The claims' shared blocks `F` hold none of the constants. -/
theorem table_once (hO : (tableCellZ Z).Ok S0 R W m0) (hh : ∀ q, GBase S0 R W (tableCellZ Z).B m0 q → ¬ InHole q) (hF : ∀ q, ConstByte q → ¬ InWords F q) (hS : rt.budget ≤ S) :
    TableRun (CC) (cellView Z) S where
  new_sub _ _ h := h
  unseen_keep hag h := ⟨mapped_of_agree h.1 fun q hq ↦ hag q (.inl hq), fun hw ↦
    h.2 (LocalJob.wordAt_congr hw fun i hi ↦ (hag _ (.inl (tableCell_all.mp (.inl (in_at hi))))).symm)⟩
  seen_keep {h _ _} hag hs := ⟨OnceCell.modeAt_congr (md := .seen (h.blocks babyTable)) hO.read hs.1 fun q hq ↦ hag q (tableCell_mem rfl hq), hs.2⟩
  rd := by
    rintro h σ d hs ⟨hi, hl, -⟩ q hq
    have hi : GInv S0 tb R W (tableCellZ Z).B m0 σ d := hi
    have hA : (tableCellZ Z).A q → (CC).Rd d q := fun h ↦ .inr (.inr ⟨hs.word, h⟩)
    rcases hq with hq | ⟨_, hg, b, hb, hq⟩
    · exact hA (tableCell_all.mpr hq)
    · cases hg
      have ho := (hs.blk b hb).2.2 _ hq
      rw [at_off] at ho
      rcases hi.base_or ho with (h | ⟨l, hls, hin⟩ | h) | h
      · exact .inl (.inl h)
      · exact absurd (by rw [at_off]; exact hq) (hs.view.2.1 b hb l hls _ hin)
      · exact h.elim hA fun hz ↦ absurd hz (hs.view.2.2 q ⟨b, hb, hq⟩)
      · exact .inl (.inr (hi.marked.mpr h))
  load hk hpc hrt htab k1 k2 := cell_load hk hpc hrt htab k1 k2
  call hcl _ _ H hstk := cell_call hh hF hS hcl H hstk

end

end

#guard_axioms table_once

end ProverX64V3Clmul.Hints
