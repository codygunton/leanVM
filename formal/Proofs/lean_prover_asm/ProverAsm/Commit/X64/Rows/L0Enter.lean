module

public import ProverAsm.Commit.X64.Rows.L0Handoff
import ProverAsm.Commit.X64.Rows.L0Walk
import ProverAsm.Commit.X64.Rows.L0Groups
import ProverAsm.Commit.X64.Finish.Nodes
import ProverAsm.Commit.X64.Keep.JReady
import ProverAsm.Commit.X64.CommitRegions
import ProverAsm.Commit.X64.RegionsRo
import ProverAsm.Heavy

/-!
# C4.08: from the return of `group_positions` to the entry of `rows`

`RowsPreAtL0_holds`: the run from directive 3283 to the entry of `rows` (`l0_enter`), which has the precondition of the
rows' theorems (`RowsPre`, `RowsMore`), from the state's facts `L0RowsHandoff`.
-/

namespace Deployment.C4.Target

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement (TablesAt tableRegions RodataSafe vtableRegions dispatchVtables tlsIndexRegions TlsIndexAt)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverAsm.Commit.X64 ProverAsm.Commit.X64.Rows ProverAsm.Commit.X64.Keep
open ProverAsm.Commit.X64.RunLayers (Agree)

public section

theorem RowsPreAtL0_holds [Host] : RowsPreAtL0 := by
  intro rt S σ T pool wp cell sc k kr logN ρ b w msg qs stackPtr groupPtr m hp hpr hcxa h N rows nLanes rw' packet
  obtain ⟨hdf, h16, hRt, hnw, hP, hN6, hρ1, hρ4, hN63, hl0, hlr, hlen, hqs, hq, hD, hB, hM, hsp, hsl, hgrp, hmsg2, hgcap,
    hdb, hres, hT, hV, hRo, hR, hSc, hPF, hA, hI, hbyte, hit, hitRo, hx1, hx2, hoff, hrec, hsz, hfew, hlive⟩ := h
  have hS : StackOk m (S + 8) := hRt.1
  obtain ⟨⟨cap, hc0, hc8, hc16, hccap, hccap', hcne, hcal⟩, hgu⟩ := id hgrp
  have f8 : off (frameAt m 336) 8 = frameAt m 344 := fr_add m 336 8
  have f16 : off (frameAt m 336) 16 = frameAt m 352 := fr_add m 336 16
  rw [f8] at hc8
  rw [f16] at hc16
  refine (l0_enter hp hS hnw hc8 hc16 hsl hsp ⟨cap, hc0⟩).mono fun st ⟨hpc, hret, c, rdi, rsi, rdx, rcx, r8, r9, harg⟩ => ?_
  have hcell : cell = sc.tbs 0 + addrOf workerIdDtpoffLabel := hP.1.2.2.2.2.1
  subst hcell
  have hnw' : (rspOf m).toNat + 7768 ≤ 2 ^ 64 := hnw
  have fr : ∀ {o n}, 8 ≤ o → o + n ≤ 7768 → OffStack m (S + 8) (frameAt m o) n := fun h1 h2 =>
    frame_off hS h1 (show _ ≤ _ by omega)
  have agr : ∀ {a n}, OffStack m (S + 8) a n → Agree m.dmem st.data.dmem a n := fun h => c.agree hS h
  have pk : ∀ {o n}, 1504 + o + n ≤ 7768 → Agree m.dmem st.data.dmem (off packet o) n := fun {o n} h => by
    rw [show off packet o = frameAt m (1504 + o) from fr_add m 1504 o]
    exact agr (fr (by omega) (by omega))
  have pu : ∀ {o v}, o ≤ 400 → UsizeAt m.dmem (off packet o) v → UsizeAt st.data.dmem (off packet o) v := fun ho h =>
    h.agree (pk (by omega))
  have pu0 : ∀ {v}, UsizeAt m.dmem packet v → UsizeAt st.data.dmem packet v := fun h =>
    h.agree (agr (fr (o := 1504) (by decide) (by decide)))
  have prec : Agree m.dmem st.data.dmem packet codewordBytes := agr (fr (o := 1504) (by decide) (by decide))
  -- the regions, one by one
  have rg : ∀ r ∈ [(frameAt m 256, 24), (packet, codewordBytes), (stackPtr, 8 * msg.length),
      (groupPtr, 8 * (l0Positions logN ρ w qs).length)] ++ (CodewordBuf m.dmem packet).toList ++
        nttRegions (frameAt m 1576) b.ev b.tb N, Agree m.dmem st.data.dmem r.1 r.2 := fun r hr =>
    agr (hR.entry (List.mem_append_left _ hr)).1
  have mStack : (stackPtr, 8 * msg.length) ∈ [(frameAt m 256, 24), (packet, codewordBytes), (stackPtr, 8 * msg.length),
      (groupPtr, 8 * (l0Positions logN ρ w qs).length)] ++ (CodewordBuf m.dmem packet).toList ++
        nttRegions (frameAt m 1576) b.ev b.tb N :=
    List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
  have mGroup : (groupPtr, 8 * (l0Positions logN ρ w qs).length) ∈ [(frameAt m 256, 24), (packet, codewordBytes),
      (stackPtr, 8 * msg.length), (groupPtr, 8 * (l0Positions logN ρ w qs).length)] ++ (CodewordBuf m.dmem packet).toList ++
        nttRegions (frameAt m 1576) b.ev b.tb N :=
    List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have hbuf : ∀ r ∈ CodewordBuf m.dmem packet, Agree m.dmem st.data.dmem r.1 r.2 := fun r hr =>
    rg r (List.mem_append_left _ (List.mem_append_right _ (Option.mem_toList.mpr hr)))
  have hntt : ∀ r ∈ nttRegions (frameAt m 1576) b.ev b.tb N, Agree m.dmem st.data.dmem r.1 r.2 := fun r hr =>
    rg r (List.mem_append_right _ hr)
  have hrsp8 : off (rspOf st.data) 8 = rspOf m := by rw [c.rsp]; exact BitVec.sub_add_cancel _ _
  have hreg : rowsRegions st.data msg.length (l0Positions logN ρ w qs).length b.ev b.tb N =
      [(frameAt m 256, 24), (packet, codewordBytes), (stackPtr, 8 * msg.length),
        (groupPtr, 8 * (l0Positions logN ρ w qs).length)] ++ (CodewordBuf m.dmem packet).toList ++
          nttRegions (frameAt m 1576) b.ev b.tb N := by
    unfold rowsRegions
    rw [rdi, rsi, rdx, rcx, r9, codewordBuf_agree prec]
  have hr8 : (reg st.data .r8).toNat = msg.length := by rw [r8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl.1]
  have hrw0 : 0 < rw' := Nat.lt_of_lt_of_le hl0 hlr
  have hrw64 : rw' ≤ 64 := Nat.min_le_right _ _
  obtain ⟨hC, hNt, hTr, hrow⟩ := id hD
  -- the encoded data at the entry
  have hNt1 : NttAt st.data.dmem (off packet 72) b.ev b.tb N := by
    rw [show off packet 72 = frameAt m 1576 from fr_add m 1504 72] at hNt ⊢
    exact hNt.agree fun r hr => hntt r (by simpa only [RunLayers.nttRegionsL, nttRegions] using hr)
  have hTr1 : CutTreeAt st.data.dmem (off packet 120) b.nodes N (cutOf N) (committedWord logN ρ w) := by
    obtain ⟨hv, ⟨hd1, hd2⟩, h24, h32⟩ := hTr
    have e24 : off (off packet 120) 24 = off packet 144 := addr_add _ _ _
    have e32 : off (off packet 120) 32 = off packet 152 := addr_add _ _ _
    rw [e24] at h24
    rw [e32] at h32
    refine ⟨hv.agree (pk (by decide)), ⟨hd1, hd2.agree ?_⟩, by rw [e24]; exact pu (by decide) h24, by
      rw [e32]; exact pu (by decide) h32⟩
    rw [ProverAsm.Commit.X64.Finish.length_flatMap_digest]
    obtain ⟨cap', h0, -, -, hle, -⟩ := hv
    have hblk : (b.nodes, 32 * cap') ∈ σ.live := by
      have := hdb (b.nodes, 32 * wordOf m.dmem (off packet 120) 8) (by
        unfold dataBlocks
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rwa [wordOf_usize h0] at this
    have hap := hlive _ hblk
    intro i hi
    have hi' : i < 32 * cap' := Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hle)
    have hS1 := hS.1
    have e0 : (rspOf m - BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 8 := Fragment.sub_toNat (by omega)
    have e1 : (b.nodes + BitVec.ofNat 64 i).toNat = b.nodes.toNat + i := toNat_add_ofNat _ _ (by
      unfold NoWrap at hd1; omega)
    refine c.same _ fun hin => ?_
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, inRange_iff (by omega), e0, e1] at hin
    unfold Apart at hap
    dsimp only at hap
    omega
  have hC1 : CodewordAt st.data.dmem packet N ρ rw' (laneMsg w nLanes rw' rows) w := codewordAt_agree hC prec hbuf fun _ => rfl
  have hCm : CodewordAt st.data.dmem packet N ρ rw' (laneMsg w nLanes rw' rows) msg := codewordAt_agree hC prec hbuf hM.1
  have hD1 : ProverAsm.Statement.Whir.ProverDataAt st.data.dmem packet b logN ρ w := ⟨hC1, hNt1, hTr1, pu (by decide) hrow⟩
  -- the tag
  have hB0 := hB
  unfold L0RowsBacking at hB0
  obtain ⟨hdeep, hmaxg, htag⟩ := hB0
  have tagBack : ∀ {t}, UsizeAt st.data.dmem packet t → UsizeAt m.dmem packet t := fun ht =>
    htag.elim (fun h => usizeAt_back h (pu0 h) ht) fun h => h.elim (fun h => usizeAt_back h.1 (pu0 h.1) ht)
      fun h => usizeAt_back h.1 (pu0 h.1) ht
  have hB1 : L0RowsBacking st.data.dmem packet T N ρ rw' nLanes :=
    ⟨pu (by decide) hdeep, pu (by decide) hmaxg, htag.imp pu0 (Or.imp (And.imp pu0 (pu (by decide)))
      (And.imp pu0 (And.imp_left (pu (by decide)))))⟩
  have hM1 : L0RowsMsg st.data.dmem packet w msg :=
    ⟨fun ht => hM.1 (tagBack ht), fun ht => hM.2 fun h => ht (pu0 h)⟩
  have hKs : KsAt st.data.dmem stackPtr msg := by
    by_cases ht : UsizeAt m.dmem packet 2
    · obtain ⟨h1, h2⟩ := (hmsg2 ht).1
      refine ⟨h1, h2.agree ?_⟩
      rw [RunLayers.length_flatMap_toBytes]
      exact rg (stackPtr, 8 * msg.length) mStack
    · rw [hM.2 ht]
      exact ksAt_nil _
  -- the positions
  obtain ⟨hps0, hpsS, hpsN, hpsL⟩ := l0Positions_facts logN ρ w hqs hq
  have hgu1 : ∀ i (hi : i < (l0Positions logN ρ w qs).length),
      UsizeAt st.data.dmem (off groupPtr (8 * i)) (l0Positions logN ρ w qs)[i] := fun i hi =>
    (hgu.2 i hi).agree ((rg (groupPtr, 8 * (l0Positions logN ρ w qs).length) mGroup).shift (by omega))
  have h16' : (rspOf st.data).toNat % 16 = 8 := by
    have h1 : (rspOf st.data).toNat = (rspOf m).toNat - 8 := by rw [c.rsp]; exact Fragment.sub_toNat (n := 8) (by have := hS.1; omega)
    have h2 := hS.1
    omega
  have hP1 := c.poolReady hA hP hRt.2.2.1 hI.2.1
  have hA1 := c.sharedApart hA
  -- a byte off what the call and its dispatches write
  have rbyte : ∀ {q}, (q = sc.tbs 0 + addrOf inTaskDtpoffLabel ∨ InRegions (tlsIndexRegions [addrOf inTaskTlsIndexLabel,
      addrOf scratchTlsIndexLabel] ++ vtableRegions (dispatchVtables rowsVtables)) q) → RowsByte S σ T pool wp sc st.data q := by
    intro q hq
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hbyte q hq
    exact ⟨c.kept q b1, b2, b3, fun h => b4 (c.sub h), b5, fun h => b7 (c.shared hA h), by rw [rdi]; exact b6⟩
  have roKeep : ∀ {q}, InRegions (tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel] ++
      vtableRegions (dispatchVtables rowsVtables)) q → st.data.dmem.get? q = m.dmem.get? q := fun hq =>
    c.keep _ (hbyte _ (.inr hq)).2.2.2.1
  have idx : ∀ {t}, t ∈ [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel] → TlsIndexAt m.dmem t →
      TlsIndexAt st.data.dmem t := fun {t} ht ⟨a1, a2, a3⟩ =>
    ⟨fun i hi => c.kept _ (a1 i hi), a2, a3.of_agree fun i hi => roKeep ⟨(t, 16),
      List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩), by
        rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
        exact ProverX64V3Clmul.Runtime.inRange_add (by show 16 < 2 ^ 64; decide) (by show 8 + i < 16; omega)⟩⟩
  have hV1 : VtablesAt st.data.dmem rowsVtables := fun v hv =>
    ⟨(hV v hv).1.of_agree fun i hi => roKeep ⟨(addrOf v.1, vtableCall + 8),
      List.mem_append_right _ (List.mem_map.mpr ⟨(v.1, vtableCall + 8), List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩), by
        rw [addr_add]
        exact ProverX64V3Clmul.Runtime.inRange_add (by show vtableCall + 8 < 2 ^ 64; decide) (by show vtableCall + i < vtableCall + 8; omega)⟩, (hV v hv).2⟩
  have hI1 : InlineDispatchPre S σ T pool wp sc rowsVtables st.data :=
    ⟨c.rodata hA hI.1, fun p hp h => hI.2.1 p hp (c.sub h), (idx (by simp) hx1).1, (idx (by simp) hx1).2.2,
      hI.2.2.2.2.of_agree fun i hi => by
        obtain rfl : i = 0 := by omega
        rw [show ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a from fun a => BitVec.add_zero a]
        exact c.keep _ (hbyte _ (.inl rfl)).2.2.2.1⟩
  refine ⟨hpc, hret, c.rsp, rdi, rsi, rdx, rcx, r9, hD1, hB1, hM1, ?_, ?_⟩
  · refine ⟨c.df.trans hdf, h16', c.rtPre hRt, hP1, b.ev, b.tb, ?_, ?_, hr8, ?_, ?_, hps0, ?_, hpsS, hpsN, hrw0, hN63, ?_, ?_,
      c.tables hS hT, hV1, c.rodata hA hRo, ?_, ?_, ?_, ?_⟩
    · rw [rsi, show frameAt m 1576 = off packet 72 from (fr_add m 1504 72).symm]
      exact hNt1
    · rw [rdx]
      exact hCm
    · rw [rcx]
      exact hKs
    · exact wordOf_usize harg
    · rw [r9]
      exact hgu1
    · rw [rdi]
      exact fun i hi => c.kept _ (hres i hi)
    · exact (ProverAsm.Bus.X64.wordAt_of_usizeAt harg).1
    · rw [hreg]
      exact c.regionsRo hR
    · rw [hreg]
      exact hSc
    · rw [hreg]
      exact ⟨c.offStack hPF.1, hPF.2⟩
    · rw [hreg]
      exact hA1
  · -- the stack argument is the 8 bytes at the caller's RSP, on the caller's stack
    have hS1 := hS.1
    have hS2 := hS.2.1
    have eS : (rspOf m - BitVec.ofNat 64 (S + 8)).toNat = (rspOf m).toNat - (S + 8) := Fragment.sub_toNat hS1
    have argS : ∀ {q}, InRange (rspOf m) 8 q → scratchRet m (S + 8) q := fun hq => by
      unfold scratchRet
      rw [inRange_iff (by omega)] at hq ⊢
      omega
    have argM : ∀ {q}, InRange (rspOf m) 8 q → (st.data.dmem.get? q).isSome := fun hq =>
      c.kept _ (mapped_of_scratchRet hS (argS hq))
    have argOff : OffStack st.data S (rspOf m) 8 := by
      refine ⟨by show _ ≤ _; omega, ?_⟩
      rw [c.base]
      unfold Apart
      omega
    have argRes : Apart (rspOf m) 8 (frameAt m 256) 24 := .inl (by
      rw [show (frameAt m 256).toNat = (rspOf m).toNat + 256 from toNat_add_ofNat _ _ (by omega)]
      omega)
    have argB : ∀ q, InRange (rspOf m) 8 q → RowsByte S σ T pool wp sc st.data q := fun q hq =>
      ⟨argM hq, hRt.2.2.2.1 q (argS hq), fun l hl i hi h => hRt.2.2.2.2.2 l hl i hi (by
          rw [ProverAsm.Commit.X64.Keep.eq_of_inRange_one h]
          exact argS hq),
        fun h => by
          obtain ⟨-, h2⟩ := argOff
          rw [c.base] at h2
          unfold scratchRet at h
          rw [c.base, inRange_iff (by omega)] at h
          rw [inRange_iff (by omega)] at hq
          unfold Apart at h2
          omega,
        fun h => hI.2.1 q h (argS hq), fun h => shared_off hA (c.shared hA h) (argS hq), fun h => by
          rw [rdi, inRange_iff (by rw [show (frameAt m 256).toNat = (rspOf m).toNat + 256 from toNat_add_ofNat _ _ (by omega)]; omega),
            show (frameAt m 256).toNat = (rspOf m).toNat + 256 from toNat_add_ofNat _ _ (by omega)] at h
          rw [inRange_iff (by omega)] at hq
          omega⟩
    have hsz' : 8 * (rw' * 2 ^ N) < 2 ^ 63 := hsz
    have hsize : (l0Positions logN ρ w qs).length * rw' ≤ rw' * 2 ^ N := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hpsL
    refine
      { dispatch := hI1
        arg := by rw [hrsp8, rdi]; exact ⟨argOff, fun i hi => (argB _ (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)).own, argRes⟩
        argByte := by rw [hrsp8]; exact argB
        inTask := rbyte (.inl rfl)
        itArg := by rw [hrsp8]; exact fun h => (hbyte _ (.inl rfl)).2.2.2.1 (argS h)
        itArgs := fun ev tb hN2 hin => ?_
        itRo := hitRo
        ro := fun r hr q hq => ?_
        record := by rw [rdx]; exact fun i hi => c.kept _ (hrec i hi)
        inTaskIndex := idx (by simp) hx1
        scratchIndex := idx (by simp) hx2
        dtpoff := hoff
        cxa := hcxa
        size := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hsize) hsz'
        few := hfew
        dim := by omega
        fits := by
          show rw' * 2 ^ N ≤ 2 ^ 61
          omega
        subBlocks := fun ht deep hdp => ?_ }
    · rw [rsi, show frameAt m 1576 = off packet 72 from (fr_add m 1504 72).symm] at hN2
      obtain ⟨rfl, rfl⟩ := nttAt_unique hN2 hNt1
      rw [hr8, hreg] at hin
      obtain ⟨r, hr, hq⟩ := hin
      exact hit ⟨r, List.mem_append_left _ hr, hq⟩
    · have hin : InRegions (tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel] ++
          vtableRegions (dispatchVtables rowsVtables)) q := by
        rcases List.mem_append.mp hr with hr | hr
        · refine ⟨r, List.mem_append_left _ ?_, hq⟩
          simpa [tlsIndexRegions] using hr
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
          refine ⟨(addrOf v.1, vtableCall + 8),
            List.mem_append_right _ (List.mem_map.mpr ⟨(v.1, vtableCall + 8), List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩), ?_⟩
          exact inRange_shift hq
      exact ⟨rbyte (.inr hin), fun h => hit (h ▸ (let ⟨r, hr, hq⟩ := hin; ⟨r, List.mem_append_right _ hr, hq⟩))⟩
    · rw [rdx] at ht hdp ⊢
      rw [show deep = planDeepStart T N rw' ρ from
        (wordOf_usize hdp).symm.trans (wordOf_usize (pu (o := 32) (by decide) hdeep))]
      refine ⟨subBlock_small hrw64, N, Nat.sub_le _ _, ?_⟩
      have ht0 := tagBack ht
      rcases htag with h | ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd ((wordOf_usize h).symm.trans (wordOf_usize ht0)) (by decide)
      · rw [wordOf_usize (pu (o := 64) (by decide) h), Nat.mul_comm]
      · exact absurd ((wordOf_usize h).symm.trans (wordOf_usize ht0)) (by decide)

end

#guard_axioms RowsPreAtL0_holds

end Deployment.C4.Target
