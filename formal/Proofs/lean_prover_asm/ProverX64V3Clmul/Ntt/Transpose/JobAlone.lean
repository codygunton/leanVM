module

public import ProverX64V3Clmul.Ntt.Transpose.JobRoom
public import ProverAsm.Runtime.LibcWitness.DispatchRoom
import ProverAsm.Heavy

/-!
# The transpose's job on one thread, at a dispatch for several workers

On a host whose `drain` makes one claim of all tasks, a dispatch for `T` workers is one claim's run. The dispatch's
facts (`EntryOk`, `Site`) hold for one worker too (`Disp.one`), and at the claim's own entry, where memory is as at
`drain`'s call but in bytes that no claim uses.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- **The dispatch `D` for one worker**, in the memory `d`. -/
abbrev Disp.one (D : Disp) (d : DataMem) : Disp := { D with T := 1, mem := d }

end

public section

section
variable [Kraken.Labels] {D : Disp} {d : DataMem} {q : BitVec 64}

omit [Kraken.Labels] in
theorem Disp.one_stacks (hT : 1 ≤ D.T) (h : (D.one d).Stacks q) : D.Stacks q :=
  h.imp_left fun ⟨w, hw, h⟩ => ⟨w, Nat.lt_of_lt_of_le hw hT, h⟩

omit [Kraken.Labels] in
theorem Disp.one_id (hT : 1 ≤ D.T) (h : (D.one d).Id q) : D.Id q :=
  h.imp_right fun ⟨h1, w, hw, h⟩ => ⟨h1, w, Nat.lt_of_lt_of_le hw hT, h⟩

omit [Kraken.Labels] in
theorem Disp.one_local (hT : 1 ≤ D.T) (h : (D.one d).Local q) : D.Local q := by
  rcases h with h | h | h | ⟨i, h0, hi, -⟩
  · exact .inl (Disp.one_stacks hT h)
  · exact .inr (.inl (Disp.one_id hT h))
  · exact .inr (.inr (.inl h))
  · have hi : i < 1 := hi
    omega

theorem Disp.one_barred (h : (D.one d).Barred q) : D.Barred q := by
  rcases h with (h | ⟨h, -⟩ | ⟨i, hi, h0, -⟩ | h | ⟨h, -⟩) | h
  · exact .inl (.inl h)
  · exact absurd (show 2 ≤ 1 from h) (by decide)
  · have hi : i < 1 := hi
    omega
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact absurd (show 2 ≤ 1 from h) (by decide)
  · exact .inr h

theorem Disp.one_fixed (hT : 1 ≤ D.T) (h : (D.one d).Fixed q) : D.Fixed q := by
  rcases h with h | h | h | ⟨w, hw, h⟩ | h | h | ⟨h, -⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl ⟨w, Nat.lt_of_lt_of_le hw hT, h⟩)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact absurd (show 2 ≤ 1 from h) (by decide)
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))

omit [Kraken.Labels] in
theorem Disp.one_rtMem (hT : 1 ≤ D.T) (hk : Kept D.mem d) (h : RtMem D.σ 1 D.lines d q) :
    RtMem D.σ D.T D.lines D.mem q :=
  (LibcWitness.rtMem_back hk h).imp_right fun h => h.imp_right fun ⟨i, hi, h⟩ => ⟨i, Nat.lt_of_lt_of_le hi hT, h⟩

/-- **What `drain`'s entry says**, for one worker in a memory `d` that keeps the runtime and the scratches. -/
theorem LocalJob.EntryOk.one (E : LocalJob.EntryOk D) (hT : 1 ≤ D.T) (hr : RtAt D.rt D.σ d)
    (ht : TlsScratch D.σ D.T D.tbs D.off D.lines d) (hk : Kept D.mem d) : LocalJob.EntryOk (D.one d) where
  rt := hr
  tls i hi := by
    have hw : ∀ {j}, j < 1 → j < D.T := fun h => Nat.lt_of_lt_of_le h hT
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ht i (hw hi)
    exact ⟨h1, h2, fun j hj => h3 j (hw hj), h4, h5,
      fun p hp => ⟨(h6 p hp).1, (h6 p hp).2.1, fun j hj => (h6 p hp).2.2 j (hw hj)⟩, h7⟩
  loc q hq := by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := E.loc q (Disp.one_local hT hq)
    exact ⟨⟨h1, h2, fun i hi => h3 i (Nat.lt_of_lt_of_le hi hT)⟩, hk q h4⟩
  cell q hq h := E.cell q (Disp.one_id hT hq) (Disp.one_stacks hT h)
  bar q hq := by
    obtain ⟨h1, h2, h3, h4⟩ := E.bar q (Disp.one_barred hq)
    exact ⟨fun h => h1 (Disp.one_stacks hT h), fun h => h2 (Disp.one_id hT h), fun h => h3 (Disp.one_rtMem hT hk h),
      fun w hw => h4 w (Nat.lt_of_lt_of_le hw hT)⟩
  fix q hq := by
    obtain ⟨h1, h2, h3⟩ := E.fix q (Disp.one_fixed hT hq)
    exact ⟨fun h => h1 (Disp.one_stacks hT h), fun h => h2 (Disp.one_rtMem hT hk h),
      fun w hw => h3 w (Nat.lt_of_lt_of_le hw hT)⟩

end

end

end ProverAsm.Runtime

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

variable [Kraken.Labels] {D : Disp} {t : TCapture} {d d0 : DataMem}

/-- **The job's site for one worker**, in a memory `d` that has the bytes that the claims use as `D.mem` has them. -/
theorem Site.one (h : Site D t) (hT : 1 ≤ D.T) (hr : RtAt D.rt D.σ d)
    (ht : TlsScratch D.σ D.T D.tbs D.off D.lines d) (hk : Kept D.mem d)
    (he : ∀ q, Shared t D.job.data q → d.get? q = D.mem.get? q) : Site (D.one d) t where
  ok := h.ok.one hT hr ht hk
  entry := h.entry
  tasks := h.tasks
  cap := h.cap.move fun r hr q hq => he q (.inl ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hq⟩)
  geom := h.geom
  nw := h.nw
  apart := h.apart
  align := h.align
  bytes q hq := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.bytes q hq
    exact ⟨fun h => h1 (Disp.one_local hT h), hk q h2, fun h => h3 (Disp.one_rtMem hT hk h),
      fun h => h4 (Disp.one_barred h), fun w hw => h5 w (Nat.lt_of_lt_of_le hw hT)⟩
  fixed q hq hf := h.fixed q hq (Disp.one_fixed hT hf)
  off := h.off
  tls := by
    obtain ⟨h1, h2, h3, h4⟩ := h.tls
    refine ⟨fun i hi => hk _ (h1 i hi), h2, h3.of_agree fun i hi => he _ (.inl ⟨(tlsIndex, 16),
      List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩), h4⟩
    show InRange tlsIndex 16 (tlsIndex + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
    exact LocalJob.inRange_add (k := 8) (by omega) (by decide)
  cells := fun i hi => h.cells i (Nat.lt_of_lt_of_le hi hT)
  cxa := h.cxa
  room := h.room
  stop := h.stop

/-- The message is the same there. -/
theorem TCapture.SameMsg.one (hm : t.SameMsg d0 D.mem) (h : Site D t)
    (he : ∀ q, Shared t D.job.data q → d.get? q = D.mem.get? q) : t.SameMsg d0 d := fun i hi j hj =>
  (hm i hi j hj).trans (tile_same h.geom (fun q hq => he q (.inl ⟨(t.msg, 8 * t.msgLen), List.mem_cons_self, hq⟩)) hi
    hj).symm

end

#guard_axioms Site.one

end ProverX64V3Clmul.Ntt.Transpose
