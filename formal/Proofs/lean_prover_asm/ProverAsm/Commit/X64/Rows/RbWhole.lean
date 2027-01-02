module

public import ProverAsm.Commit.X64.Rows.RbTail
public import ProverAsm.Commit.X64.Rows.DedupRun
public import ProverAsm.Commit.X64.Rows.CosetRun
import ProverAsm.Heavy

/-!
# `additive_ntt_f64::rows`, tag 2: from the entry to the last dispatch

- `rebuild_site`: from the entry to the dispatch of `Rebuild::run` (583);
- `AtSite.walked`: the site at a cut of a walk that started at it, with the blocks that the walk allocated;
- `built_site`: from there to the last dispatch (2024).
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Runtime (AllocAbort MemoryAbort)
open ProverAsm.Commit.X64.RebuildNext (NextSpec)
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.RowsDisp (runSite br2Site)

open ProverX64V3Clmul.Runtime (AllocAbort MemoryAbort ReserveStopFor)
open ProverAsm.Commit.X64.RebuildNext (IsRun NextSpec)
open ProverX64V3Clmul.Ntt.GatheredRun (mul_ev add_ev sub_ev)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym reserveLbl reserveLbl_eq)

set_option Elab.async false

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sn N start deep maxG nl n : Nat} {σ0 σ : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat}
  {ev tb : BitVec 64} {m0 : MachineData} {L nb bs : List (BitVec 64 × Nat)} {ls : Nat → BitVec 64 × Nat}
  {W : BitVec 64 → Prop} {d : DataMem} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **The site at a cut before any dispatch**, with the blocks that the walk allocated. -/
theorem AtSite.first (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0)
    (hmore : RowsMore S σ0 T pool wp sc N n ps m0) (hW : ArmPre rt S σ0 N n ps msg (reg m0 .rcx) m0) (hS : 608 ≤ S)
    (hc : Std1 c = true) {M : Nat} (hstd : StdCut 608 M [1] [] σ0 S m0 c g) (hx : ExOk 608 [1] c [] = true)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hb : Blks rt σ0 m0 nb st.data) :
    ∃ σ, AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 nb σ sc.lines nb (InRange (reg m0 .rdi) 24)
      st.data.dmem := by
  obtain ⟨σ, hl, hs⟩ := since_base hpre hmore hW hS hc hstd hx hA hb
  have hla0 : LiveApart σ0 m0.dmem := hpre.2.2.1.2.2.1
  refine ⟨σ, hpre, hmore, hS, hW.ctx hS, hs, fun _ hq => .inl hq, fun b hb' => by
    rw [hl]; exact List.mem_append_left _ hb', fun b hb' j hj => (hb.new hb' hj).imp id .inl, fun b hb' i hi he => ?_⟩
  have h0 : 0 < b.2 := (hs.disp.1.2.1.2.2 b (by rw [hl]; exact List.mem_append_left _ hb')).2.2.2.2.1
  have hjl : b ∈ σ0.live := by
    rw [he] at h0 ⊢
    refine (hpre.2.2.2.1.1.2.2.2.1 i hi).2.1 ?_
    unfold lineBlock lineBytes at h0
    omega
  exact (hb.new hb' h0).elim (hla0.1 b hjl 0 h0) (not_none_of_some ((hla0.2.2 b hjl).1 0 h0))

/-- **The site at a cut of a walk that started at it**, with the blocks `nb` that the walk allocated. -/
theorem AtSite.walked (h : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ ls bs W d)
    (hW : ArmPre rt S σ N n ps msg (reg m0 .rcx) { m0 with dmem := d }) (hc : Std1 c = true) {M : Nat}
    (hstd : StdCut 608 M [1] [] σ S { m0 with dmem := d } c g) (hx : ExOk 608 [1] c [] = true)
    (hA : At2 k { m0 with dmem := d } 608 (Out 608 [] σ S { m0 with dmem := d }) (Hp σ { m0 with dmem := d }) c P g st
      (rtRel σ.own)) (hb : Blks rt σ { m0 with dmem := d } nb st.data) (hbs : ∀ b ∈ bs, b ∈ L) :
    ∃ σ' W', AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 (nb ++ L) σ' ls (nb ++ L) W' st.data.dmem ∧
      ∀ b ∈ L, ∀ i < b.2, st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) := by
  have hC := hW.ctx h.stack
  obtain ⟨σ', hrt, hl, hnb⟩ := hb
  have hdty : DirtyOk 608 c = true := std1_dirty hc
  have hfr := exit_frame (R := InRange (reg m0 .rdi) 24) hC hA hstd (fun r hr b z hb j hj => by
      obtain rfl := List.mem_singleton.mp hr
      rw [region1_eq hA hc (by decide)] at hb
      cases hb
      exact inRange_lt hj) (lim := []) hx (st' := st) (by rw [List.append_nil]; exact hA.frame)
  have hla := h.since.disp.1.2.1
  have hnew : ∀ b ∈ nb, b ∉ σ.live := fun b hb hb0 => by
    have hbm := hla.2.2 b hb0
    have h0 := hbm.2.2.2.2.1
    exact ((hnb b hb).2.2.2.2 0 h0).1.elim (hla.1 b hb0 0 h0) (not_none_of_some (hbm.1 0 h0))
  have hR : Stretch rt S m0 [] nb σ σ' d st.data.dmem :=
    { rt := hrt.1
      thr := hrt.threads
      own := fun q hq => (hrt.2 q hq).imp id .inl
      same := hfr.mono fun q hq => by
        rcases hq with hq | hq | hq | hq | hq
        · exact .inl hq
        · exact .inr (.inl hq)
        · exact .inr (.inr (.inl (.inl hq)))
        · exact absurd hq not_inRegions_nil
        · exact .inr (.inr (.inr hq))
      kept := fun q hq hm => hA.kept.off q (fun ho => hq (.inl ho)) hm
      still := fun b hb _ => by rw [hl]; exact List.mem_append_right _ hb
      gone := fun b hb => by cases hb
      fresh := fun b hb hn => by
        rw [hl] at hb
        have hb := (List.mem_append.mp hb).resolve_right hn
        refine ⟨hb, fun q hq => ?_⟩
        obtain ⟨j, hj, rfl⟩ := InRange.exists hq
        exact ((hnb b hb).2.2.2.2 j hj).1.imp id .inl }
  refine ⟨σ', _, h.next (L' := nb ++ L) (fun b hb => by cases hb) hR (fun b hb _ => List.mem_append_right _ (hbs b hb))
    (fun b hb => List.mem_append_left _ hb) fun b hb => ?_, fun b hb i hi => ?_⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact .inr ⟨by rw [hl]; exact List.mem_append_left _ hb, hnew b hb⟩
    · exact .inl ⟨hb, fun h => by cases h⟩
  · obtain ⟨-, h2, h3, -, h5, -⟩ := h.block hb (inRange_lt hi)
    exact mine_kept hC hA hdty ⟨h2, h3, h5, not_inRegions_nil⟩

/-- **From the entry to the dispatch of `Rebuild::run`.** -/
theorem rebuild_site (hp : Placed code k) (hmal : MallocSpec rt Sr)
    (hres : ReserveStopFor AllocAbort pcsReserveSym 48 8 rt Sr) (hSr : Sr + 608 ≤ S) (hnext : NextSpec rt Sn)
    (hSn : Sn + 608 ≤ S) (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0)
    (hmore : RowsMore S σ0 T pool wp sc N n ps m0) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0)
    (hok : RebuildOk N start deep maxG nl n msg.length) :
    Eventually (step1 Host.exe) (fun st => AllocAbort st ∨ ∃ L cap cs g σ,
      RbSite k rt S σ0 T pool wp cell sc N start deep maxG nl n lane msg ps m0 L cap cs g st σ)
      ⟨m0, Host.addrOf k⟩ := by
  have hS : 608 ≤ S := by omega
  have htot : totOf (subsOf ps (N - deep)).length n (N - deep) < 2 ^ 60 := by
    obtain ⟨-, -, -, -, ev, tb, -, -, -, -, -, -, -, hs, hlt, -⟩ := hpre
    exact tot_lt hW.deep_le hs hlt hok.fits
  refine (subs_run hp hmal hSr hW).bind fun st1 h1 => ?_
  rcases h1 with h1 | h1
  · exact .done _ (.inl h1)
  refine (dedup_run hp hW hS h1).bind fun st2 h2 => ?_
  refine (first_run hp hmal hSr hnext hSn hW hok h2).bind fun st3 h3 => ?_
  rcases h3 with h3 | ⟨i, g, h3⟩
  · exact .done _ (.inl h3)
  refine (cosets_run hp hres hSr hnext hSn hW hW.few (ps.length + 1) i (by omega) g st3 h3).bind fun st4 h4 => ?_
  rcases h4 with h4 | ⟨g, h4⟩
  · exact .done _ (.inl h4)
  refine (buf_run hp hmal hSr hW htot h4).mono fun st5 h5 => h5.imp id fun ⟨g, hA⟩ => ?_
  obtain ⟨L, cap, cs, hT⟩ := hA.p
  have hc : Std1 nT = true := by decide +kernel
  obtain ⟨σ, hs⟩ := AtSite.first hpre hmore hW.toArmPre hS hc (std7 hW.toArmPre hS hA hc rfl) (by decide +kernel) hA
    hT.blks
  exact ⟨L, cap, cs, g, σ, hW, hok, htot, hA, hT, hs⟩

/-- **From the dispatch of `Rebuild::run` to the last dispatch.** -/
theorem built_site {ka kf kr kb kl N0 Sd Sc cap : Nat} {cs : List Coset} {st1 : MachineState} (hp : Placed code k)
    (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hres : ReserveStopFor AllocAbort pcsReserveSym 48 8 rt Sr)
    (hSr : Sr + 608 ≤ S) (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N)
    (hE : RowsEnv rt S cell (sc.tbs 0) sc.off ka kf kr N0 Sd Sc)
    (hkb : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure02.code kb)
    (hkl : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.StageFill.code kl)
    (hent : Kraken.label! runSite.tramp = Host.addrOf (kb + 0)) (hb1 : rt.budget + 448 ≤ Sd)
    (hb2 : rt.budget + N0 + 368 ≤ Sd) (hb3 : 504 ≤ Sd)
    (h : RbSite k rt S σ0 T pool wp cell sc N start deep maxG nl n lane msg ps m0 L cap cs g st1 σ) :
    Eventually (step1 Host.exe) (fun st => MemoryAbort st ∨ ∃ σf d1 X val cap parts ls bs W g σ,
      BtSite k rt S σ0 σf T pool wp cell sc N start deep maxG nl n lane msg ps m0 d1 X val cap parts ls bs W g st σ ∧
        bs = btL cap n ps X g) st1 := by
  have hreb := h.reb
  have hW0 := hreb.toArmPre
  have hok := h.ok
  have hS := h.site.stack
  have hN63 := hreb.N_le
  have hnt : 2 ^ (N - deep) / 8 ≤ 2 ^ 62 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show N - deep ≤ 63 by omega)
    omega
  refine (h.run hp hN hE hkb hkl hent hb1 hb2 hb3).bind fun st2 h2 => ?_
  rcases h2 with h2 | R
  · exact .done _ (.inl h2)
  refine (h.after hp hfree hSr hnt R).bind fun st3 ⟨σ4, ls2, W2, g3, hs3, hA3, hk3⟩ => ?_
  have hW3 := hs3.armPre hW0
  obtain ⟨hdf3, h34, hg3⟩ := hA3.p
  have hfx := h.rebT.fix
  let X : Tag2.Old := ⟨g 24, g 54, totOf (subsOf ps (N - deep)).length n (N - deep), sc.tbs 0 + addrOf inTaskDtpoffLabel⟩
  have hA3' : At2 k { m0 with dmem := st3.data.dmem } 608 (Out 608 [] σ4 S { m0 with dmem := st3.data.dmem })
      (Hp σ4 { m0 with dmem := st3.data.dmem }) zA
      (Allocd rt σ4 { m0 with dmem := st3.data.dmem } [] [] (Tag2.fixZ N deep n X ps.length)) g3 st3 (rtRel σ4.own) :=
    { hA3 with
      p := ⟨hdf3, fun _ _ => rfl, fun p hp => by
        have f : ∀ (j : Nat) {v : BitVec 64}, j < 62 → j ≠ 33 → j ≠ 34 → j ≠ 57 → g j = v → g3 j = v :=
          fun _ _ h1 h2 h3 h4 hv => (hg3 _ h1 h2 h3 h4).trans hv
        simp only [Tag2.fixZ, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact f 21 (by decide) (by decide) (by decide) (by decide) (hfx (21, _) (by simp [fixR, fixN]))
        · exact f 22 (by decide) (by decide) (by decide) (by decide) (hfx (22, _) (by simp [fixR, fixN]))
        · exact f 23 (by decide) (by decide) (by decide) (by decide) (hfx (23, _) (by simp [fixR, fixN]))
        · exact f 25 (by decide) (by decide) (by decide) (by decide) (hfx (25, _) (by simp [fixR, fixN]))
        · exact f 60 (by decide) (by decide) (by decide) (by decide) h.rebT.g60
        · exact f 36 (by decide) (by decide) (by decide) (by decide) (hfx (36, _) (by simp [fixR, fixN]))
        · exact f 56 (by decide) (by decide) (by decide) (by decide) h.rebT.g56
        · exact f 55 (by decide) (by decide) (by decide) (by decide) h.rebT.g55
        · exact f 24 (by decide) (by decide) (by decide) (by decide) rfl
        · exact f 54 (by decide) (by decide) (by decide) (by decide) rfl
        · exact h34, σ4, ⟨hs3.since.disp.1, fun _ h => .inl h, fun _ _ hn => hn, rfl, rfl⟩, rfl,
          fun _ hb => by cases hb⟩ }
  refine (Tag2.places_filled hp hmal hSr hW3 hN63 hA3').bind fun st4 h4 => ?_
  rcases h4 with h4 | h4
  · exact .done _ (.inl (.inl h4))
  refine (Tag2.parts_run hp hmal hres hSr hW3 (by omega) h4).bind fun st5 h5 => ?_
  rcases h5 with h5 | h5
  · exact .done _ (.inl (.inl h5))
  refine (Tag2.dn_step hp hS hW3 h5).mono fun st6 ⟨cap6, parts, g6, hA6⟩ => .inr ?_
  have hR6 := hA6.p.1
  have hc : Std1 Tag2.dq = true := by decide +kernel
  obtain ⟨σ6, W6, hs6, hk6⟩ := hs3.walked hW3 hc (std7 hW3 hS hA6 hc rfl) (by decide +kernel) hA6 hR6.arm.blks
    (fun _ hb => hb)
  have hlen : (subsOf ps (N - deep)).length = parts.length := by rw [runs_subs hR6.runs, List.length_map]
  have hla := hs6.since.disp.1.2.1
  have hB := hs3.since.disp.1.2.1.2.2 _ (hs3.live _ List.mem_cons_self)
  refine ⟨σ4, st3.data.dmem, X, _, cap6, parts, ls2, _, W6, g6, σ6,
    { arm0 := hW0, arm := hW3, start_le := hreb.start_le, deep_le := hreb.deep_le, N_le := hN63, dim0 := hreb.dim0
      fits := hok.fits, small := hok.block, lanes := hreb.lanes, cut := hA6, site := hs6, nodup := ?_, ptr8 := hB.2.2.1
      rows := fun r hr l hl => ?_, val_eq := fun _ _ => rfl, tot := by
        show totOf (subsOf ps (N - deep)).length n (N - deep) = _
        rw [hlen]
      tot_lt := h.tot, it := rfl }, rfl⟩
  · -- the blocks are live, and the new ones are none of the old
    have h1 := hR6.arm.blks.apart
    obtain ⟨σ7, hrt7, hl7, hnb7⟩ := hR6.arm.blks
    have hnd7 : (([partB cap6 g6, outB n ps.length g6] ++ [(g6 24, 8 * ps.length)]) ++ σ4.live).Nodup := by
      rw [← hl7]; exact live_nodup hrt7.1.2.1
    have hnd3 : [(g 54, 8 * totOf (subsOf ps (N - deep)).length n (N - deep)), (g 24, 8 * ps.length)].Nodup := by
      have h0 := h.nodup
      have hm := h.rebT.mem
      rcases List.mem_cons.mp hm with hm | hm
      · have hp := (h.rebT.perm.cons (g 54, 8 * totOf (subsOf ps (N - deep)).length n (N - deep))).nodup_iff.mp h0
        simp only [List.nodup_cons, List.mem_cons, not_or] at hp
        exact absurd hm.symm hp.1.2.1
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
        intro he
        rw [← he] at hm
        exact (List.nodup_cons.mp h0).1 hm
    have h2 := List.nodup_append'.mp hnd7
    exact List.nodup_append'.mpr ⟨h2.1, hnd3, fun b hb hb' => h2.2.2 hb (hs3.live b hb')⟩
  · have hr' : r < (rbX N start deep maxG nl n msg ps m0 cs ev tb g).outRows := by
      show r < (subsOf ps (N - deep)).length * 2 ^ (N - deep)
      rw [hlen]; exact hr
    have hg := R.ended.good r hr' l hl
    intro i hi
    have hb := hg i hi
    have h8 : i < 8 := by rwa [K.toBytes, RunLayers.length_wordBytes] at hi
    have hlt : r * n + l < totOf (subsOf ps (N - deep)).length n (N - deep) := by
      have h1 : (r + 1) * n ≤ (subsOf ps (N - deep)).length * 2 ^ (N - deep) * n := Nat.mul_le_mul_right _ hr'
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ (N - deep))] at h1
      show _ < (subsOf ps (N - deep)).length * (n * 2 ^ (N - deep))
      omega
    have e : off (off (g 54) (8 * (r * n))) (8 * l) + BitVec.ofNat 64 i =
        g 54 + BitVec.ofNat 64 (8 * (r * n + l) + i) := by
      simp only [off, addr_add, Nat.mul_add, Nat.add_assoc]
    have hb : st2.data.dmem.get? (off (off (g 54) (8 * (r * n))) (8 * l) + BitVec.ofNat 64 i) = _ := hb
    rw [e] at hb
    show st6.data.dmem.get? (off (g 54) _ + BitVec.ofNat 64 i) = _
    rw [off, addr_add, hk6 _ List.mem_cons_self _ (by show _ < 8 * totOf _ _ _; omega), hk3 _ (by omega)]
    exact hb

end

#guard_axioms rebuild_site
#guard_axioms built_site

end

end ProverAsm.Commit.X64.Rows
