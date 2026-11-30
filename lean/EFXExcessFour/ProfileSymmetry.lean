module

public import EFXExcessFour.OpposingPaths

/-! Relabelling the three physical source pairs without changing the allocation. -/

@[expose] public section

namespace EFXExcessFour.ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

def swapAB (profile : ThreePairProfile X p) : ThreePairProfile X p where
  a := profile.b
  b := profile.a
  c := profile.c
  ab := profile.ab.symm
  ac := profile.bc
  bc := profile.ac
  x := profile.y
  alpha := profile.beta
  y := profile.x
  beta := profile.alpha
  d := profile.d
  e := profile.e
  distinct := by
    have hp : [p, profile.x, profile.alpha, profile.y, profile.beta, profile.d, profile.e].Perm
        [p, profile.y, profile.beta, profile.x, profile.alpha, profile.d, profile.e] := by
      exact List.Perm.cons p
        ((List.perm_append_comm (l₁ := [profile.x, profile.alpha])
          (l₂ := [profile.y, profile.beta])).append_right [profile.d, profile.e])
    exact hp.nodup_iff.mp profile.distinct
  bundle_a := profile.bundle_b
  bundle_b := profile.bundle_a
  bundle_c := profile.bundle_c
  singletons := fun i hia hib hic => profile.singletons i hib hia hic
  free_iff := profile.free_iff

def swapBC (profile : ThreePairProfile X p) : ThreePairProfile X p where
  a := profile.a
  b := profile.c
  c := profile.b
  ab := profile.ac
  ac := profile.ab
  bc := profile.bc.symm
  x := profile.x
  alpha := profile.alpha
  y := profile.d
  beta := profile.e
  d := profile.y
  e := profile.beta
  distinct := by
    have hp : [p, profile.x, profile.alpha, profile.y, profile.beta, profile.d, profile.e].Perm
        [p, profile.x, profile.alpha, profile.d, profile.e, profile.y, profile.beta] := by
      exact List.Perm.cons p (List.Perm.cons profile.x (List.Perm.cons profile.alpha
        (List.perm_append_comm (l₁ := [profile.y, profile.beta])
          (l₂ := [profile.d, profile.e]))))
    exact hp.nodup_iff.mp profile.distinct
  bundle_a := profile.bundle_a
  bundle_b := profile.bundle_c
  bundle_c := profile.bundle_b
  singletons := fun i hia hib hic => profile.singletons i hia hic hib
  free_iff := profile.free_iff

def rotate (profile : ThreePairProfile X p) : ThreePairProfile X p :=
  profile.swapAB.swapBC

def swapWithinA (profile : ThreePairProfile X p) : ThreePairProfile X p where
  a := profile.a
  b := profile.b
  c := profile.c
  ab := profile.ab
  ac := profile.ac
  bc := profile.bc
  x := profile.alpha
  alpha := profile.x
  y := profile.y
  beta := profile.beta
  d := profile.d
  e := profile.e
  distinct := by
    have hp : [p, profile.x, profile.alpha, profile.y, profile.beta, profile.d, profile.e].Perm
        [p, profile.alpha, profile.x, profile.y, profile.beta, profile.d, profile.e] := by
      exact List.Perm.cons p (List.Perm.swap _ _ _)
    exact hp.nodup_iff.mp profile.distinct
  bundle_a := by simpa [Finset.pair_comm] using profile.bundle_a
  bundle_b := profile.bundle_b
  bundle_c := profile.bundle_c
  singletons := profile.singletons
  free_iff := profile.free_iff

def swapWithinB (profile : ThreePairProfile X p) : ThreePairProfile X p :=
  profile.swapAB.swapWithinA.swapAB

def swapWithinC (profile : ThreePairProfile X p) : ThreePairProfile X p :=
  profile.swapBC.swapWithinB.swapBC

end EFXExcessFour.ThreePairProfile
