import RatioMaximum
import Sharp20
namespace Review.Manuscript.Ratio
theorem maximum_separation : MaximumSeparation :=
  maximum_of_value_bound Complexity.sharp_centered_value
#print axioms maximum_separation
end Review.Manuscript.Ratio
